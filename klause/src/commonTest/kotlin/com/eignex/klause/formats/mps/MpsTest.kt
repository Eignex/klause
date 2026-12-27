package com.eignex.klause.formats.mps

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SemanticRational.Companion.ofLong
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.util.perCharSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MpsTest {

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
    fun `parsing should read rows columns rhs and bounds into a model`() {
        val text = """
            NAME          TEST
            ROWS
             N  COST
             L  C1
             G  C2
             E  C3
            COLUMNS
                M1        'MARKER'                 'INTORG'
                X1        COST           1.0   C1             1.0
                X1        C2             1.0
                M2        'MARKER'                 'INTEND'
                X2        COST           2.0   C1             1.0
                X2        C3             1.0
            RHS
                RHS       C1             4.0   C2             1.0
                RHS       C3             2.0
            BOUNDS
             UP BND       X1            10.0
             FR BND       X2
            ENDATA
        """.trimIndent()

        val model = Mps.parse(text)

        assertEquals("TEST", model.name)
        assertEquals(ObjectiveSense.MINIMIZE, model.sense)
        assertEquals(listOf("X1", "X2"), model.variables.map { it.name })
        assertEquals(MpsVar("X1", integer = true, lower = 0.0, upper = 10.0), model.variables[0])
        assertEquals(MpsVar("X2", integer = false, lower = null, upper = null), model.variables[1])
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
    fun `duplicate negative zero should preserve the projection sign`() {
        val model = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST -0.0\n X COST -0.0\nENDATA")

        assertEquals((-0.0).toRawBits(), model.objective.coeffs.single().toRawBits())
    }

    @Test
    fun `an indeterminate binary64 range should fail tolerant parsing`() {
        val text = "ROWS\n E R\nCOLUMNS\n X R 1\nRHS\n RHS R 1e400\nRANGES\n RNG R -1e400\nENDATA"

        assertFailsWith<MpsFormatException> { Mps.parse(text) }
    }

    @Test
    fun `a value bound with no value should be rejected`() {
        val ex = assertFailsWith<MpsFormatException> {
            Mps.parse("ROWS\n N COST\nCOLUMNS\n X1 COST 1\nBOUNDS\n UP X1\nENDATA")
        }
        assertTrue("needs a column and a value" in ex.message.orEmpty(), ex.message.orEmpty())
    }

    @Test
    fun `valueless bounds with a redundant value should bind the positional column`() {
        val cases = listOf(
            Triple("BV B x 1", MpsVar("x", integer = true, lower = 0.0, upper = 1.0), true),
            Triple("FR B x 0", MpsVar("x", integer = false, lower = null, upper = null), false),
            Triple("MI B x 0", MpsVar("x", integer = false, lower = null, upper = null), false),
            Triple("PL B x 0", MpsVar("x", integer = false, lower = 0.0, upper = null), false),
            Triple("BV x", MpsVar("x", integer = true, lower = 0.0, upper = 1.0), true),
        )
        for ((bound, expectedX, binaryX) in cases) {
            val text = """
                ROWS
                 N COST
                COLUMNS
                 x COST -1
                 1 COST 0
                 0 COST 0
                BOUNDS
                 $bound
                ENDATA
            """.trimIndent()
            val model = Mps.parse(text)
            val source = assertNotNull(model.toLinearSourceProblem())

            assertEquals(expectedX, model.variables[0], bound)
            assertEquals(MpsVar("1", integer = false, lower = 0.0, upper = null), model.variables[1], bound)
            assertEquals(MpsVar("0", integer = false, lower = 0.0, upper = null), model.variables[2], bound)
            assertEquals(if (binaryX) setOf(0) else emptySet(), source.binaryColumns, bound)
        }
    }

    @Test
    fun `bounds entries with unexpected fields or non-numeric trailing tokens should be rejected`() {
        val lines = listOf("BV B x 1 2", "BV B x bad", "UP B x 1 2", "FR B x 0 1")
        for (line in lines) {
            val text = """
                ROWS
                 N COST
                COLUMNS
                 x COST 1
                 1 COST 0
                BOUNDS
                 $line
                ENDATA
            """.trimIndent()
            assertFailsWith<MpsFormatException>(line) { Mps.parse(text) }
        }
    }

    @Test
    fun `a column declared both binary and semi-continuous should be rejected`() {
        val pairs = listOf(
            "BV B x\n SC B x 5",
            "SC B x 5\n BV B x",
            "BV B x\n SI B x 5",
            "SI B x 5\n BV B x",
        )
        for (bounds in pairs) {
            val text = """
                ROWS
                 N COST
                COLUMNS
                 x COST 1
                BOUNDS
                 $bounds
                ENDATA
            """.trimIndent()
            assertFailsWith<MpsFormatException>(bounds) { Mps.parse(text) }
        }
    }

    @Test
    fun `a variable should default to the zero to positive-infinity range`() {
        val text = """
            ROWS
             N  COST
             G  C1
            COLUMNS
                X1        COST           1.0   C1             1.0
            ENDATA
        """.trimIndent()

        val v = Mps.parse(text).variables.single()

        assertEquals(0.0, v.lower)
        assertNull(v.upper) // +infinity
        assertTrue(!v.integer)
    }

    @Test
    fun `marker used as a column or row name should preserve coefficients`() {
        val model = Mps.parse(
            """
            ROWS
             N COST
             L MARKER
            COLUMNS
             MARKER COST 2
             X MARKER 3
            ENDATA
            """.trimIndent(),
        )

        assertEquals(listOf("MARKER", "X"), model.variables.map { it.name })
        assertEquals(2.0, model.objective.coeffs.single())
        assertEquals(3.0, model.constraints.single().coeffs.single())
    }

    @Test
    fun `the integer marker action should be independent of its label`() {
        val model = Mps.parse(
            """
            ROWS
             N COST
            COLUMNS
             M0 MARKER INTORG
             X COST 1
             INTORG2 MARKER INTEND
             Y COST 2
            ENDATA
            """.trimIndent(),
        )

        assertEquals(listOf(true, false), model.variables.map { it.integer })
    }

    @Test
    fun `a marker integer without a bounds entry should default to binary`() {
        val cases = listOf("", "BOUNDS\n", "BOUNDS\n UP BND Y 5\n")
        for (bounds in cases) {
            val text = "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1\n" +
                " M1 'MARKER' 'INTEND'\n Y COST 1\n${bounds}ENDATA"

            val variable = Mps.parse(text).variables.first()

            assertEquals(MpsVar("X", integer = true, lower = 0.0, upper = 1.0), variable, bounds)
        }
    }

    @Test
    fun `explicit bounds should replace a marker integer binary default`() {
        val cases = listOf(
            Triple("LO BND X 2", 2.0, null),
            Triple("LI BND X 2", 2.0, null),
            Triple("UP BND X 5", 0.0, 5.0),
            Triple("UI BND X 5", 0.0, 5.0),
            Triple("FX BND X 2", 2.0, 2.0),
            Triple("FR BND X", null, null),
            Triple("MI BND X", null, null),
            Triple("PL BND X", 0.0, null),
            Triple("BV BND X", 0.0, 1.0),
        )
        for ((bound, lower, upper) in cases) {
            val text = "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1\n" +
                " M1 'MARKER' 'INTEND'\nBOUNDS\n $bound\nENDATA"

            val variable = Mps.parse(text).variables.single()

            assertEquals(MpsVar("X", integer = true, lower = lower, upper = upper), variable, bound)
        }
    }

    @Test
    fun `a negative UI bound should drop the implicit lower bound like an integer marker with UP`() {
        val uiText = """
            OBJSENSE MAX
            ROWS
             N COST
            COLUMNS
             X COST 1
            BOUNDS
             UI B X -1
            ENDATA
        """.trimIndent()
        val upText = """
            OBJSENSE MAX
            ROWS
             N COST
            COLUMNS
             M0 'MARKER' 'INTORG'
             X COST 1
             M1 'MARKER' 'INTEND'
            BOUNDS
             UP B X -1
            ENDATA
        """.trimIndent()
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

        for (overrides in listOf(SemanticOverrides(), exact)) {
            val uiModel = Mps.parse(uiText, overrides)
            val upModel = Mps.parse(upText, overrides)

            assertEquals(MpsVar("X", integer = true, lower = null, upper = -1.0), uiModel.variables.single())
            assertEquals(upModel.variables.single(), uiModel.variables.single())
            assertEquals(
                upModel.sourceNumbers()?.variableBounds?.map { it.first?.fraction to it.second?.fraction },
                uiModel.sourceNumbers()?.variableBounds?.map { it.first?.fraction to it.second?.fraction },
            )
        }

        val explicitLower = Mps.parse(
            """
            ROWS
             N COST
            COLUMNS
             X COST 1
            BOUNDS
             LO B X 0
             UI B X -1
            ENDATA
            """.trimIndent(),
        )
        assertEquals(MpsVar("X", integer = true, lower = 0.0, upper = -1.0), explicitLower.variables.single())
    }

    @Test
    fun `ranges should resolve into two-sided bounds`() {
        val cases = listOf(
            Triple("L", 6.0, 4.0 to 10.0), // [rhs - |R|, rhs]
            Triple("G", 6.0, 10.0 to 16.0), // [rhs, rhs + |R|]
            Triple("E", 6.0, 10.0 to 16.0), // R >= 0: [rhs, rhs + R]
            Triple("E", -6.0, 4.0 to 10.0), // R < 0: [rhs + R, rhs]
        )
        for ((type, range, expected) in cases) {
            val text = "ROWS\n N COST\n $type C1\nCOLUMNS\n X1 COST 1.0 C1 1.0\n" +
                "RHS\n RHS C1 10.0\nRANGES\n RNG C1 $range\nENDATA"
            val c = Mps.parse(text).constraints.single()
            assertEquals(expected, c.lower to c.upper, "range $type $range")
        }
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
