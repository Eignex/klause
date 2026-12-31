package com.eignex.klause.formats.mps

import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MpsBoundsTest {

    @Test
    fun `a value bound with no value should be rejected`() {
        val source = "ROWS\n N COST\nCOLUMNS\n X1 COST 1\nBOUNDS\n UP X1\nENDATA"

        assertFailsWith<MpsFormatException> { Mps.parse(source) }
        Mps.parse(source.replace("UP X1", "UP BND X1 1"))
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
    fun `a semi-continuous or semi-integer column without LO should default its active lower bound to one`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))
        val five = BigFraction.ofLong(5)
        val cases = listOf("SC" to false, "SI" to true)

        for ((boundType, integer) in cases) {
            val text = """
                ROWS
                 N COST
                COLUMNS
                 X COST 1
                BOUNDS
                 $boundType BND X 5
                ENDATA
            """.trimIndent()
            for (overrides in listOf(SemanticOverrides(), exact)) {
                val label = "$boundType $overrides"
                val model = Mps.parse(text, overrides)
                val source = assertNotNull(model.toLinearSourceProblem(), label)
                val expectedExact = if (overrides == exact) listOf(BigFraction.ONE to five) else null

                assertEquals(MpsVar("X", integer = integer, lower = 1.0, upper = 5.0), model.variables.single(), label)
                assertEquals(
                    expectedExact,
                    model.sourceNumbers()?.variableBounds?.map { it.first?.fraction to it.second?.fraction },
                    label,
                )
                assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO)), label)
                assertNull(source.checkMpsWitness(listOf(half)), label)
                assertNotNull(source.checkMpsWitness(listOf(BigFraction.ONE)), label)
                assertNotNull(source.checkMpsWitness(listOf(five)), label)
            }
        }
    }

    @Test
    fun `an explicit zero LO bound should override the semi-continuous default active lower bound`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))
        val five = BigFraction.ofLong(5)
        val cases = listOf(
            Triple("LO BND X 0", "SC BND X 5", false),
            Triple("SC BND X 5", "LO BND X 0", false),
            Triple("LO BND X 0", "SI BND X 5", true),
            Triple("SI BND X 5", "LO BND X 0", true),
        )

        for ((firstBound, secondBound, integer) in cases) {
            val text = """
                ROWS
                 N COST
                COLUMNS
                 X COST 1
                BOUNDS
                 $firstBound
                 $secondBound
                ENDATA
            """.trimIndent()
            for (overrides in listOf(SemanticOverrides(), exact)) {
                val label = "$firstBound / $secondBound $overrides"
                val model = Mps.parse(text, overrides)
                val source = assertNotNull(model.toLinearSourceProblem(), label)
                val expectedExact = if (overrides == exact) listOf(BigFraction.ZERO to five) else null

                assertEquals(MpsVar("X", integer = integer, lower = 0.0, upper = 5.0), model.variables.single(), label)
                assertEquals(
                    expectedExact,
                    model.sourceNumbers()?.variableBounds?.map { it.first?.fraction to it.second?.fraction },
                    label,
                )
                assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO)), label)
                assertEquals(!integer, source.checkMpsWitness(listOf(half)) != null, label)
                assertNotNull(source.checkMpsWitness(listOf(BigFraction.ONE)), label)
                assertNotNull(source.checkMpsWitness(listOf(five)), label)
            }
        }
    }

    @Test
    fun `an explicit positive LO bound should override the semi-continuous default active lower bound`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))
        val two = BigFraction.ofLong(2)
        val fiveHalves = BigFraction.of(bigIntOf(5), bigIntOf(2))
        val five = BigFraction.ofLong(5)
        val cases = listOf(
            Triple("SC", "2.5", fiveHalves),
            Triple("SI", "2", two),
        )

        for ((boundType, lowerText, lowerFraction) in cases) {
            val integer = boundType == "SI"
            val text = """
                ROWS
                 N COST
                COLUMNS
                 X COST 1
                BOUNDS
                 LO BND X $lowerText
                 $boundType BND X 5
                ENDATA
            """.trimIndent()
            for (overrides in listOf(SemanticOverrides(), exact)) {
                val label = "$boundType LO $lowerText $overrides"
                val model = Mps.parse(text, overrides)
                val source = assertNotNull(model.toLinearSourceProblem(), label)
                val expectedExact = if (overrides == exact) listOf(lowerFraction to five) else null

                assertEquals(
                    MpsVar("X", integer = integer, lower = lowerText.toDouble(), upper = 5.0),
                    model.variables.single(),
                    label,
                )
                assertEquals(
                    expectedExact,
                    model.sourceNumbers()?.variableBounds?.map { it.first?.fraction to it.second?.fraction },
                    label,
                )
                assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO)), label)
                assertNull(source.checkMpsWitness(listOf(BigFraction.ONE)), label)
                assertNull(source.checkMpsWitness(listOf(lowerFraction - half)), label)
                assertNotNull(source.checkMpsWitness(listOf(lowerFraction)), label)
                assertNotNull(source.checkMpsWitness(listOf(five)), label)
            }
        }
    }
}
