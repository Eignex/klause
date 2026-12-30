package com.eignex.klause.cli

import org.junit.BeforeClass
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

// In the weighted triangle cover, the first incumbent costs 2.25 (`1.25 + 1`). The optimum is 2.
@RunWith(Parameterized::class)
class MpsModeOptimalityGapTest(private val maximize: Boolean) {
    companion object {
        @JvmStatic
        @BeforeClass
        fun initializeSolver() {
            MpsModeOptimalityGapTest(false).triangleCover("--exact")
        }

        @JvmStatic
        @Parameterized.Parameters(name = "maximize={0}")
        fun directions(): List<Boolean> = listOf(false, true)
    }

    private val sign = if (maximize) "-" else ""

    @Test
    fun `an incumbent within the optimality gap should be reported optimal with its proved bound`() {
        // Presolve moves the costs onto Booleans, whose search opens at the optimum and leaves no gap to report.
        val text = triangleCover("--presolve", "off", "--source-relative-optimality-tolerance", "1/2")

        assertPrints(text, "s OPTIMUM FOUND", "o ${sign}2.25", "c optimizationStatus=gap-optimum")
        assertTrue("c objectiveBoundDirection=${if (maximize) "upper" else "lower"}" in text.lines(), text)
        assertTrue("c objectiveBound=${sign}2" in text.lines(), text)
    }

    @Test
    fun `exact MPS loading should close the bound before claiming an optimum`() {
        val text = triangleCover("--exact")

        assertPrints(text, "o ${sign}2", "c optimizationStatus=attained-optimum")
        assertFalse("objectiveBound=" in text, text)
    }

    private fun triangleCover(vararg flags: String): String = solveSource(
        ".mps",
        """
        OBJSENSE
         ${if (maximize) "MAX" else "MIN"}
        ROWS
         N COST
         G R1
         G R2
         G R3
        COLUMNS
         M0 'MARKER' 'INTORG'
         X1 COST ${sign}1.25 R1 1
         X1 R3 1
         X2 COST ${sign}1 R1 1
         X2 R2 1
         X3 COST ${sign}1 R2 1
         X3 R3 1
         M1 'MARKER' 'INTEND'
        RHS
         RHS R1 1 R2 1
         RHS R3 1
        BOUNDS
         UP B X1 1
         UP B X2 1
         UP B X3 1
        ENDATA
        """.trimIndent(),
        "-e", "cp", "-p", "1", *flags,
    )
}
