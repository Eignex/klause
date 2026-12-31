package com.eignex.klause.lowering

import com.eignex.klause.ir.IntDomain
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertTrue

class ProblemBuilderTest {
    @Test
    fun `shared builder products should use the real namespace despite overlapping finite ids`() {
        val builder = ProblemBuilder()
        builder.newBool("b")
        builder.newInt(IntDomain(0, 1), "i")
        val x = builder.newReal(-1.0, 1.0, "x")
        val result = builder.newReal(0.0, 1.0, "result")

        builder.continuousProduct(x, x, result)
        val problem = builder.build()

        assertTrue(problem.factors.single().boolVars.isEmpty())
        assertTrue(problem.factors.single().intVars.isEmpty())
        assertContentEquals(intArrayOf(x, result), problem.factors.single().variables.reals)
    }
}
