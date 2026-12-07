package com.eignex.klause.ir

import kotlin.test.Test
import kotlin.test.assertEquals

class ToleranceRowScaleTest {
    private fun source(vararg coefficients: Long) = LinearSourceProblem(
        listOf(LinearSourceVariable("x", false)),
        coefficients.map { LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ofLong(it)))) },
    )

    @Test
    fun `a row of large coefficients should take the power of two that rounds its largest magnitude to one`() {
        assertEquals(listOf(-35), source(30_000_000_000L).toleranceRowExponents)
    }

    @Test
    fun `a matrix inside the no scaling window should keep every row in source units`() {
        assertEquals(listOf(0, 0), source(1L, 4L).toleranceRowExponents)
    }
}
