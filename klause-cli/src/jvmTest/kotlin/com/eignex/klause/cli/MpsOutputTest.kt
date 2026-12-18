package com.eignex.klause.cli
import com.eignex.klause.cli.mode.LinearSourceOutput
import com.eignex.klause.cli.mode.renderLinearSourceWitness
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MpsOutputTest {
    @Test
    fun `a multi term source objective should describe the exact published coordinates`() {
        val source = assertNotNull(Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n X COST 0.1\n Y COST 0.2\nBOUNDS\n FR B X\n FR B Y\nENDATA",
        ).toLinearSourceProblem())
        val third = BigFraction.ofLong(3).reciprocal()
        val point = assertNotNull(source.checkMpsWitness(listOf(third, BigFraction.ofLong(2) * third)))
        val output = LinearSourceOutput()

        val text = captureStdout {
            output.onArithmeticIncumbent(renderLinearSourceWitness(point),
                SourceValue.Rational(assertNotNull(point.objective)))
        }

        val objective = assertNotNull(BigFraction.ofDouble(0.1)) * third +
            assertNotNull(BigFraction.ofDouble(0.2)) * BigFraction.ofLong(2) * third
        assertEquals("o $objective\nv X=1/3 Y=2/3\n", text)
    }

    @Test
    fun `a float witness should print its own coordinates`() {
        val source = assertNotNull(Mps.parse(
            "ROWS\n N COST\n E R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1 R -1\n" +
                " M1 'MARKER' 'INTEND'\n X R 1\nRHS\n RHS R 0\nBOUNDS\n BV B I\n LO B X 0\nENDATA",
        ).toLinearSourceProblem())
        val residual = assertNotNull(BigFraction.ofDouble(5e-14))
        val point = assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO, residual)))

        val rendered = renderLinearSourceWitness(point)

        assertEquals("v I=0 X=$residual", rendered)
    }

    @Test
    fun `accepted MPS objectives should retain original units and decimal formatting`() {
        val output = LinearSourceOutput()

        val text = captureStdout {
            output.onArithmeticIncumbent(
                "v X=1/2",
                SourceValue.Rational(
                    BigFraction.ONE *
                        BigFraction.ofLong(2).reciprocal(),
                ),
            )
        }

        assertEquals("o 0.5\nv X=1/2\n", text)
    }

    @Test
    fun `an exact objective with no finite decimal should print as a fraction`() {
        val third = BigFraction.ofLong(3L).reciprocal()
        val output = LinearSourceOutput()

        val text = captureStdout { output.onExactSolution("v X=1/3", third) }

        assertTrue("o 1/3" in text, text)
    }

    @Test
    fun `an exact objective with a finite decimal should stay decimal`() {
        val half = BigFraction.ofLong(2L).reciprocal()
        val output = LinearSourceOutput()

        val text = captureStdout { output.onExactSolution("v X=0.5", half) }

        assertTrue("o 0.5" in text, text)
    }

    @Test
    fun `a feasible verdict without a verified source witness should be unknown`() {
        val output = LinearSourceOutput()

        val text = captureStdout { output.onComplete(Verdict.OPTIMAL) }

        assertTrue("s UNKNOWN" in text, text)
        assertTrue("s SATISFIABLE" !in text, text)
    }
}
