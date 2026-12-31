package com.eignex.klause.formats.mps

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.perCharSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull

class MpsTest {

    @Test
    fun `parsing should read rows columns rhs and bounds with colliding column names`() {
        val text = """
            NAME          TEST
            ROWS
             N  COST
             L  C1
             G  C2
             E  C3
            COLUMNS
                M1        'MARKER'                 'INTORG'
                Aa        COST           1.0   C1             1.0
                Aa        C2             1.0
                M2        'MARKER'                 'INTEND'
                BB        COST           2.0   C1             1.0
                BB        C3             1.0
            RHS
                RHS       C1             4.0   C2             1.0
                RHS       C3             2.0
            BOUNDS
             UP BND       Aa            10.0
             FR BND       BB
            ENDATA
        """.trimIndent()

        val model = Mps.parse(text)

        assertEquals("TEST", model.name)
        assertEquals(ObjectiveSense.MINIMIZE, model.sense)
        assertEquals(listOf("Aa", "BB"), model.variables.map { it.name })
        assertEquals(MpsVar("Aa", integer = true, lower = 0.0, upper = 10.0), model.variables[0])
        assertEquals(MpsVar("BB", integer = false, lower = null, upper = null), model.variables[1])
        assertEquals(listOf(0, 1), model.objective.indices.toList())
        assertEquals(listOf(1.0, 2.0), model.objective.coeffs.toList())

        val byName = model.constraints.associateBy { it.name }
        assertEquals(null to 4.0, byName.getValue("C1").let { it.lower to it.upper }) // L: <= rhs
        assertEquals(1.0 to null, byName.getValue("C2").let { it.lower to it.upper }) // G: >= rhs
        assertEquals(2.0 to 2.0, byName.getValue("C3").let { it.lower to it.upper }) // E: == rhs
        assertEquals(listOf(0, 1), byName.getValue("C1").indices.toList())
        assertEquals(listOf(1.0, 1.0), byName.getValue("C1").coeffs.toList())
    }

    @Test
    fun `sections after ENDATA should not be read as the model`() {
        val text = """
            NAME          TRAILER
            ROWS
             N  COST
             L  C1
            COLUMNS
                X1        COST           1.0   C1             1.0
            RHS
                RHS       C1             4.0
            ENDATA
            IMPORTANCES
            X1           2
        """.trimIndent()

        val model = Mps.parse(text)

        assertEquals(listOf("X1"), model.variables.map { it.name })
        assertEquals(listOf(4.0), model.constraints.map { it.upper })
    }

    @Test
    fun `a lazy constraint should be posted as an ordinary constraint`() {
        val text = """
            NAME          LAZY
            ROWS
             N  COST
             L  C1
            LAZYCONS
             G  L1
            COLUMNS
                X1        COST           1.0   C1             1.0
                X1        L1             1.0
            RHS
                RHS       C1             4.0   L1             2.0
            ENDATA
        """.trimIndent()

        val model = Mps.parse(text)

        val l1 = model.constraints.single { it.name == "L1" }
        assertEquals(2.0 to null, l1.lower to l1.upper)
        assertEquals(listOf(1.0), l1.coeffs.toList())
    }

    @Test
    fun `a user cut should be skipped`() {
        val text = """
            NAME          CUTS
            ROWS
             N  COST
             L  C1
            USERCUTS
             L  U1
            COLUMNS
                X1        COST           1.0   C1             1.0
            RHS
                RHS       C1             4.0
            ENDATA
        """.trimIndent()

        assertEquals(listOf("C1"), Mps.parse(text).constraints.map { it.name })
    }

    @Test
    fun `a trailing dollar comment should not be read as data`() {
        val text = """
            NAME          COMMENT
            ROWS
             N  COST
             L  C1
            COLUMNS
                X1        COST           1.0   C1             1.0   ${'$'} empty column
            RHS
                RHS       C1             4.0
            ENDATA
        """.trimIndent()

        val c1 = Mps.parse(text).constraints.single()
        assertEquals(listOf(1.0), c1.coeffs.toList())
    }

    @Test
    fun `parsed numeric fields should retain decimal and scientific authority`() {
        val text = "ROWS\n N COST\n E C1\nCOLUMNS\n X COST 0.1 C1 9.007199254740993D15\n" +
            "RHS\n RHS C1 1.208925819614629174706176E24\nENDATA"

        val model = Mps.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val source = assertNotNull(model.sourceNumbers())

        assertEquals("1/10", source.objectiveCoefficients.single().fraction.toString())
        assertEquals("9007199254740993", source.constraintCoefficients.single().single().fraction.toString())
        assertEquals("1208925819614629174706176", source.constraintBounds.single().first?.fraction.toString())
    }

    @Test
    fun `unsupported exact decimal scales should decline cleanly`() {
        val tokens = listOf("1e-2147483648", "0.1e-9223372036854775808")

        for (token in tokens) {
            assertFailsWith<MpsFormatException>(token) {
                Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST $token\nENDATA",
                    SemanticOverrides(feasibilityTolerance = SourceTolerance()))
            }
        }
    }

    @Test
    fun `unchanged copies should retain exact sums with overflowing projections`() {
        val parsed = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1e308\n X COST 1e308\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val copied = parsed.copy(name = "copy")

        val source = assertNotNull(copied.toLinearSourceProblem())
        val witness = assertNotNull(source.checkMpsWitness(listOf(BigFraction.ONE)))

        assertEquals("2" + "0".repeat(308), witness.objective.toString())
    }

    @Test
    fun `binary64 duplicate sums should retain finite values after an overflowing intermediate sum`() {
        val model = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1e308\n X COST 1e308\n X COST -1e308\nENDATA")

        assertEquals(1e308, model.objective.coeffs.single())
    }

    @Test
    fun `an indeterminate binary64 range should fail tolerant parsing`() {
        val text = "ROWS\n E R\nCOLUMNS\n X R 1\nRHS\n RHS R 1e400\nRANGES\n RNG R -1e400\nENDATA"

        assertFailsWith<MpsFormatException> { Mps.parse(text) }
    }

    @Test
    fun `parsing should read objective sense and constant`() {
        val text = """
            OBJSENSE
             MAX
            ROWS
             N  COST
             G  C1
            COLUMNS
                X1        COST           3.0   C1             1.0
            RHS
                RHS       COST           7.0   C1             1.0
            ENDATA
        """.trimIndent()

        val model = Mps.parse(text)

        assertEquals(ObjectiveSense.MAXIMIZE, model.sense)
        // An RHS against the objective row is the negated objective constant.
        assertEquals(-7.0, model.objective.constant)
    }

    @Test
    fun `the first named vector of each section should be the one applied`() {
        val model = Mps.parse(
            """
            ROWS
             N COST
             G LO
             L HI
            COLUMNS
             X COST 1 LO 1
             X HI 1
             Y COST 1
            RHS
             A LO 2 HI 3
             A COST 7
             B HI 1
             B COST 5
            RANGES
             R1 HI 1
             R2 HI 2 LO 4
            BOUNDS
             UP B1 X 8
             UP B2 X 1
             BV B2 Y
            ENDATA
            """.trimIndent(),
        )

        assertEquals(listOf(2.0 to null, 2.0 to 3.0), model.constraints.map { it.lower to it.upper })
        assertEquals(-7.0, model.objective.constant)
        assertEquals(
            listOf(
                MpsVar("X", integer = false, lower = 0.0, upper = 8.0),
                MpsVar("Y", integer = false, lower = 0.0, upper = null),
            ),
            model.variables,
        )
    }

    @Test
    fun `entries without a set name should join the only named vector`() {
        val model = Mps.parse(
            """
            ROWS
             N COST
             G LO
             L HI
            COLUMNS
             X LO 1 HI 1
            RHS
             A LO 2
             HI 3
            BOUNDS
             LO 1 X 1
             UP X 8
            ENDATA
            """.trimIndent(),
        )

        assertEquals(listOf(2.0 to null, null to 3.0), model.constraints.map { it.lower to it.upper })
        assertEquals(listOf(MpsVar("X", integer = false, lower = 1.0, upper = 8.0)), model.variables)
    }

    @Test
    fun `entries without a set name should be rejected beside alternative vectors`() {
        val sections = listOf(
            "RHS" to " A C 1\n B C 2\n C 3",
            "RANGES" to " C 3\n A C 1\n B C 2",
            "BOUNDS" to " UP A X 1\n FR X\n UP B X 2",
        )
        for ((section, entries) in sections) {
            val lines = listOf("ROWS", " N COST", " L C", "COLUMNS", " X C 1", section, entries, "ENDATA")
            assertFailsWith<MpsFormatException>(section) { Mps.parse(lines.joinToString("\n")) }
        }
    }

    @Test
    fun `an objective row with multi-objective fields should be rejected`() {
        val rows = listOf(" N A 1 1 0 0\n N B 2 1 0 0", " N A\n N B 2 1 0 0", " N A 1")
        for (row in rows) {
            val text = listOf("ROWS", row, "COLUMNS", " X A 1", "ENDATA").joinToString("\n")
            assertFailsWith<MpsFormatException>(row) { Mps.parse(text) }
        }
    }

    @Test
    fun `an objective sense should be read from the header or a data line`() {
        val cases = listOf(
            "OBJSENSE MAX" to ObjectiveSense.MAXIMIZE,
            "OBJSENSE\n maximize" to ObjectiveSense.MAXIMIZE,
            "OBJSENSE\nMAX" to ObjectiveSense.MAXIMIZE,
            "OBJSENSE\nMAXIMIZE" to ObjectiveSense.MAXIMIZE,
            "OBJSENSE MINIMIZE" to ObjectiveSense.MINIMIZE,
            "OBJSENSE\n min" to ObjectiveSense.MINIMIZE,
            "OBJSENSE\nMIN" to ObjectiveSense.MINIMIZE,
            "OBJSENSE\nMINIMIZE" to ObjectiveSense.MINIMIZE,
        )
        for ((section, expected) in cases) {
            val text = listOf(section, "ROWS", " N COST", "ENDATA").joinToString("\n")
            val model = Mps.parse(text)
            assertEquals(expected, model.sense, section)
            assertEquals("COST", model.objective.name, section)
        }
    }

    @Test
    fun `an unrecognized or contradictory objective sense should be rejected`() {
        val sections = listOf(
            "OBJSENSE LARGEST",
            "OBJSENSE\n LARGEST",
            "OBJSENSE MAX 2",
            "OBJSENSE\n MAX 2",
            "OBJSENSE MAX\n MIN",
        )
        for (section in sections) {
            val text = listOf(section, "ROWS", " N COST", "ENDATA").joinToString("\n")
            assertFailsWith<MpsFormatException>(section) { Mps.parse(text) }
        }
    }

    @Test
    fun `an INDICATORS entry should gate a row on a binary column`() {
        val text = """
            ROWS
             N  COST
             L  C1
             G  C2
            COLUMNS
                X1        COST           1.0   C1             1.0
                X1        C2             1.0
                B1        COST           0.0
                B2        COST           0.0
            BOUNDS
             BV BND       B1
             BV BND       B2
            INDICATORS
             IF C1 B1 1
             IF C2 B2 0
            ENDATA
        """.trimIndent()

        val byName = Mps.parse(text).constraints.associateBy { it.name }

        assertEquals(MpsIndicator(column = 1, whenOne = true), byName.getValue("C1").indicator)
        assertEquals(MpsIndicator(column = 2, whenOne = false), byName.getValue("C2").indicator)
    }

    @Test
    fun `an INDICATORS entry naming an unknown row or column should be rejected`() {
        val head = "ROWS\n N COST\n L C1\nCOLUMNS\n X1 COST 1.0 C1 1.0\n B1 COST 0.0\nBOUNDS\n BV BND B1\n"
        for (line in listOf("IF NOSUCHROW B1 1", "IF C1 NOSUCHCOL 1")) {
            assertFailsWith<MpsFormatException>(line) { Mps.parse(head + "INDICATORS\n $line\nENDATA") }
        }
    }

    @Test
    fun `an INDICATORS entry whose trigger value is neither zero nor one should be rejected`() {
        for (value in listOf("2", "0.99999999999999999999", "1e-400")) {
            val text = "ROWS\n N COST\n L C1\nCOLUMNS\n X1 COST 1.0 C1 1.0\n B1 COST 0.0\n" +
                "BOUNDS\n BV BND B1\nINDICATORS\n IF C1 B1 $value\nENDATA"
            assertFailsWith<MpsFormatException>(value) { Mps.parse(text) }
        }
    }

    @Test
    fun `an INDICATORS entry naming a continuous column should be rejected`() {
        val text = "ROWS\n N COST\n L C1\nCOLUMNS\n X1 COST 1.0 C1 1.0\n B1 COST 0.0\n" +
            "BOUNDS\n UP BND B1 1\nINDICATORS\n IF C1 B1 1\nENDATA"

        assertFailsWith<MpsFormatException> { Mps.parse(text) }
    }

    @Test
    fun `an unknown row type should be rejected`() {
        val text = "ROWS\n X BADROW\nENDATA"
        assertFailsWith<MpsFormatException> { Mps.parse(text) }
    }

    @Test
    fun `duplicate row names should be rejected`() {
        assertFailsWith<MpsFormatException> { Mps.parse("ROWS\n L C1\n G C1\nENDATA") }
    }

    @Test
    fun `non-finite numeric fields should be rejected`() {
        assertFailsWith<MpsFormatException> { Mps.parse("ROWS\n L C1\nCOLUMNS\n X1 C1 NaN\nENDATA") }
    }

    @Test
    fun `a coefficient beyond binary64 should be rejected`() {
        assertFailsWith<MpsFormatException> { Mps.parse("ROWS\n L C1\nCOLUMNS\n X1 C1 1e400\nENDATA") }
    }

    @Test
    fun `parse should not depend on source chunk boundaries`() {
        val text = """
            NAME          t
            ROWS
             N  cost
             L  c1
            COLUMNS
                x         cost           1.0   c1             1.0
                y         cost           1.0   c1             1.0
            RHS
                rhs       c1             3.0
            BOUNDS
             UP BND       x              4.0
             UP BND       y              4.0
            ENDATA
        """.trimIndent() + "\n"
        fun shape(source: CharSource) =
            Mps.parse(source).toProblem().model.let { Triple(it.numBoolVars, it.numIntVars, it.factors.size) }
        assertEquals(shape(StringCharSource(text)), shape(perCharSource(text)))
    }
}
