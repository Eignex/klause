package com.eignex.klause.formats.mps

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SemanticRational.Companion.ofLong
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MpsNonlinearTest {

    private fun MpsModel.preparedQuadratic(): QuadraticSourceProblem {
        val ready = assertIs<DeferredSourceOutcome.Ready>(prepare(ProblemSettings()))
        return assertIs<QuadraticSourceProblem>(ready.attachment.originalSource)
    }

    @Test
    fun `a semiinteger exponent with an empty active lattice should supply zero`() {
        val source = Mps.parse(semiIntegerPower).preparedQuadratic()

        assertNotNull(source)
    }

    @Test
    fun `a semiinteger exponent with a tolerated active integer should stay variable`() {
        val tolerance = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(4)))
        val model = Mps.parse(semiIntegerPower, SemanticOverrides(feasibilityTolerance = tolerance))

        val source = model.preparedQuadratic()

        assertTrue(source.definitions.any { it is com.eignex.klause.ir.QuadraticSourceDefinition.Logarithm })
        assertTrue(source.definitions.any { it is com.eignex.klause.ir.QuadraticSourceDefinition.Exponential })
    }

    @Test
    fun `absolute tolerance should leave a nominally fixed real power exponent variable`() {
        val model = Mps.parse(power("FX B degree 2"))

        val source = model.preparedQuadratic()

        assertTrue(source.definitions.any { it is com.eignex.klause.ir.QuadraticSourceDefinition.Logarithm })
        assertTrue(source.definitions.any { it is com.eignex.klause.ir.QuadraticSourceDefinition.Exponential })
    }

    @Test
    fun `a following tree root should distinguish a free format nonlinear row header`() {
        val model = parseNonlinearRows(
            """
            |    FIRST L 3
            |    PLUS -1 -1
            |    VARIABLE E 0
            |    VARIABLE E 0
            |    SQUARE -1 -1
            |    VARIABLE E 0
            """,
        )

        assertEquals(listOf("FIRST", "VARIABLE"), model.rowNames)
    }

    @Test
    fun `a nonlinear row header and a leaf root should be resolved through adjacent records`() {
        val model = parseNonlinearRows(
            """
            | FIRST L 3
            |    PLUS -1 -1
            |    VARIABLE E 0
            | VARIABLE E -1
            |    UMINUS -1 -1
            |    VARIABLE E 0
            | LAST G 0
            | PLUS -1 -1
            | VARIABLE E 0
            """,
        )

        assertEquals(listOf("FIRST", "VARIABLE", "LAST"), model.rowNames)
    }

    @Test
    fun `a nonlinear MPS row should accept a variable named like a row sense`() {
        val model = parseNonlinearRows(
            """
            | FIRST L 3
            |    VARIABLE E -1
            |    PLUS E 4
            |    SQUARE -1 -1
            |    VARIABLE E 0
            """,
        )

        val rows = model.preparedQuadratic().linearized.rows
        assertEquals(listOf("FIRST", "PLUS"), model.rowNames)
        assertEquals(listOf(null to ofLong(3), ofLong(4) to ofLong(4)), rows.map { it.lower to it.upper })
    }

    @Test
    fun `a nonlinear MPS tree should capture a numerical source in column order`() {
        val source = Mps.parse(
            """
            NAME QUOTIENT
            ROWS
             N COST
             L KEEP
            COLUMNS
                x KEEP 1
                z COST 1
            RHS
                DATA KEEP 2
            BOUNDS
             FX BB x 2
             FR BB z
            GENCONS
             NL quotient
                z
                DIVIDE   -1 -1
                CONSTANT  6  0
                VARIABLE  x  0
            ENDATA
            """.trimIndent(),
        ).preparedQuadratic()

        assertEquals(listOf("x", "z"), source.variables.map { it.name })
    }

    @Test
    fun `a logical GENCONS operand should satisfy indicator integrality without an explicit integer section`() {
        val model = Mps.parse(
            """
            NAME LOGICAL_INDICATOR
            ROWS
             N COST
             L CAP
            COLUMNS
             B COST 0
             A COST 0
             X COST 1 CAP 1
            RHS
             RHS CAP 2
            INDICATORS
             IF CAP B 1
            GENCONS
             AND GATE
              B
              A
            ENDATA
            """.trimIndent(),
        )

        assertTrue(model.variables.first { it.name == "B" }.integer)
        assertNotNull(model.toLinearSourceProblem())
    }

    // Reads the records that `rows` states after a margin as the nonlinear rows over one variable `E`.
    private fun parseNonlinearRows(rows: String): MpsModel = Mps.parse(
        """
        |NAME NONLINEAR
        |ROWS
        | N COST
        |COLUMNS
        |    E COST 1
        |NLCONS
        $rows
        |ENDATA
        """.trimMargin(),
    )
}

private val semiIntegerPower = power("LO B degree 1.25", "SI B degree 1.75")

// The objective raises `x` to a `degree` with the given bound records.
private fun power(vararg degreeBounds: String): String = """
    NAME POWER
    ROWS
     N COST
    COLUMNS
        x COST 0
        degree COST 0
    BOUNDS
     LO B x 1
     UP B x 2
     ${degreeBounds.joinToString("\n     ")}
    NLOBJ
        POW -1 -1
        VARIABLE x 0
        VARIABLE degree 0
    ENDATA
""".trimIndent()
