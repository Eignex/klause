package com.eignex.klause.formats.flatzinc

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.approximateDouble
import com.eignex.klause.util.real.RationalPolynomial
import kotlin.test.Test
import kotlin.test.assertTrue

class FlatZincSolutionWriterNarrowingTest {
    @Test
    fun `a narrowing out of allowance should print the interval midpoint as undetermined`() {
        val program = parseFlatZinc("var 0.0..2.0: x :: output_var; solve satisfy;", exactFloats = true)
        val root = AlgebraicArithmetic().roots(RationalPolynomial.of(-1, 0, 1)).last()
        val assignment = OpenTheoryAssignment.ExactNra(ExactNraAssignment(BooleanArray(0), listOf(root)))

        val output = writeFlatZincSolution(program.sourceProgram, assignment, false, ExecutionControl { true })

        assertTrue("x = ${root.approximateDouble};" in output.lines(), output)
        assertTrue("% klause-float-rounding: x = undetermined" in output.lines(), output)
    }
}
