package com.eignex.klause.formats.mps

import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.UndeclaredIntegerBounds
import com.eignex.klause.ir.UndeclaredRealBounds
import com.eignex.klause.ir.linearRows
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class MpsSemanticsTest {
    private val zeroTolerance = SemanticOverrides(feasibilityTolerance = SourceTolerance())

    @Test
    fun `unranged integer replacements should preserve unspecified defaults and declared metadata`() {
        val source = Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1\n M1 'MARKER' 'INTEND'\nENDATA",
        )
        val overrides = SemanticOverrides(undeclaredIntegers = BoundsOverride(upper = BoundOverride.Value(3L)))

        val compiled = source.toProblem(semanticOverrides = overrides)

        assertEquals(UndeclaredIntegerBounds(0, 1), compiled.semantics.declared.undeclaredIntegers)
        assertEquals(UndeclaredIntegerBounds(0, 3), compiled.semantics.effective.undeclaredIntegers)
        assertEquals(0L, compiled.model.intBounds.lower(0))
        assertEquals(3L, compiled.model.intBounds.upper(0))
        val linear = assertNotNull(source.toLinearSourceProblem(overrides))
        assertEquals(BigFraction.ofLong(3),
            assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(3)))).objective)
        assertNull(assertNotNull(source.toLinearSourceProblem()).checkMpsWitness(listOf(BigFraction.ofLong(3))))
    }

    @Test
    fun `every explicit source range should retain its complete range under caller defaults`() {
        val ranges = listOf(
            "LO B X 0" to listOf(100L to true, -1L to false),
            "UP B X 100" to listOf(100L to true, 101L to false),
            "UP B X -100" to listOf(-101L to true, 0L to false),
            "FX B X 100" to listOf(100L to true, 99L to false),
            "FR B X" to listOf(-100L to true, 100L to true),
            "MI B X" to listOf(-100L to true, 100L to true),
            "PL B X" to listOf(100L to true, -1L to false),
            "BV B X" to listOf(1L to true, 2L to false),
            "LI B X 100" to listOf(100L to true, 99L to false),
            "UI B X 100" to listOf(100L to true, 101L to false),
        )
        val overrides = SemanticOverrides(
            undeclaredIntegers = BoundsOverride(BoundOverride.Value(-10L), BoundOverride.Value(10L)),
            undeclaredReals = BoundsOverride(
                BoundOverride.Value(SemanticRational.ofLong(-10)), BoundOverride.Value(SemanticRational.ofLong(10)),
            ),
            feasibilityTolerance = SourceTolerance(),
        )
        for (integer in listOf(false, true)) {
            val columns = if (integer) " M0 'MARKER' 'INTORG'\n X COST 1\n M1 'MARKER' 'INTEND'" else " X COST 1"
            for ((range, points) in ranges) {
                val model = Mps.parse("ROWS\n N COST\nCOLUMNS\n$columns\nBOUNDS\n $range\nENDATA", overrides)
                val source = assertNotNull(model.toLinearSourceProblem())
                for ((point, accepted) in points) {
                    assertEquals(accepted, source.checkMpsWitness(listOf(BigFraction.ofLong(point))) != null, range)
                }
            }
        }
    }

    @Test
    fun `opening unranged integer defaults should preserve both open sides without a finite window`() {
        val source = Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1\n M1 'MARKER' 'INTEND'\nENDATA",
        )
        val overrides = SemanticOverrides(undeclaredIntegers = BoundsOverride(BoundOverride.Open, BoundOverride.Open))

        val compiled = source.toProblem(semanticOverrides = overrides)

        assertTrue(compiled.model.intBounds.isOpenLower(0))
        assertTrue(compiled.model.intBounds.isOpenUpper(0))
        val linear = assertNotNull(source.toLinearSourceProblem(overrides))
        for (value in listOf(Long.MIN_VALUE, Long.MAX_VALUE)) {
            assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(value))))
        }
    }

    @Test
    fun `finite caller integer extrema should remain finite in lowering and source validation`() {
        val source = Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1\n M1 'MARKER' 'INTEND'\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        )
        val overrides = SemanticOverrides(
            undeclaredIntegers = BoundsOverride(
                BoundOverride.Value(Long.MIN_VALUE), BoundOverride.Value(Long.MAX_VALUE),
            ),
            feasibilityTolerance = SourceTolerance(),
        )

        val compiled = source.toProblem(semanticOverrides = overrides)

        assertFalse(compiled.model.intBounds.isOpenLower(0))
        assertFalse(compiled.model.intBounds.isOpenUpper(0))
        assertEquals(Long.MIN_VALUE, compiled.model.intBounds.lower(0))
        assertEquals(Long.MAX_VALUE, compiled.model.intBounds.upper(0))
        val linear = assertNotNull(source.toLinearSourceProblem(overrides))
        assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(Long.MIN_VALUE))))
        assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(Long.MAX_VALUE))))
        assertNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(Long.MAX_VALUE) + BigFraction.ONE)))
    }

    @Test
    fun `rational caller real bounds should govern exact source rows`() {
        val source = Mps.parse("ROWS\n L R\nCOLUMNS\n X R 0\nENDATA", zeroTolerance)
        val third = SemanticRational.of(BIG_ONE, bigIntOf(3))
        val overrides = SemanticOverrides(
            undeclaredReals = BoundsOverride(BoundOverride.Value(third), BoundOverride.Value(third)),
            feasibilityTolerance = SourceTolerance(),
        )

        val compiled = source.toProblem(semanticOverrides = overrides)

        val linear = assertNotNull(source.toLinearSourceProblem(overrides))
        val value = BigFraction.ofLong(3).reciprocal()
        assertNotNull(linear.checkMpsWitness(listOf(value)))
        assertTrue(compiled.sourceExact)
        assertTrue(compiled.model.factors.flatMap { it.linearRows }.all { row ->
            val constants = row.constants as IntegralConstants
            val activity = (0 until row.size).fold(BigFraction.ZERO) { sum, index ->
                sum + BigFraction.of(constants.exactCoeff(index), BIG_ONE) * value
            }
            activity == BigFraction.of(constants.exactBound, BIG_ONE)
        })
        assertNull(linear.checkMpsWitness(listOf(checkNotNull(BigFraction.ofDouble(1.0 / 3)))))
    }

    @Test
    fun `caller real endpoints beyond the text infinity convention should remain finite`() {
        val source = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1\nENDATA", zeroTolerance)
        val lower = SemanticRational.of(parseBigInt("1000000000000000000000000000000"))
        val overrides = SemanticOverrides(
            undeclaredReals = BoundsOverride(BoundOverride.Value(lower), BoundOverride.Open),
            feasibilityTolerance = SourceTolerance(),
        )

        val compiled = source.toProblem(semanticOverrides = overrides)

        val linear = assertNotNull(source.toLinearSourceProblem(overrides))
        val value = BigFraction.of(lower.numerator, lower.denominator)
        assertNotNull(linear.checkMpsWitness(listOf(value)))
        assertTrue(compiled.sourceExact)
        assertNull(linear.checkMpsWitness(listOf(value - BigFraction.ONE)))
    }

    @Test
    fun `nonfinite binary64 bound projections should preserve finite rational source authority`() {
        val source = Mps.parse("ROWS\n L R\nCOLUMNS\n X R 0\nENDATA", zeroTolerance)
        val endpoint = SemanticRational.of(parseBigInt("1" + "0".repeat(400)))
        val overrides = SemanticOverrides(
            undeclaredReals = BoundsOverride(upper = BoundOverride.Value(endpoint)),
            feasibilityTolerance = SourceTolerance(),
        )

        val compiled = source.toProblem(semanticOverrides = overrides)

        val linear = assertNotNull(source.toLinearSourceProblem(overrides))
        val value = BigFraction.of(endpoint.numerator, endpoint.denominator)
        assertNotNull(linear.checkMpsWitness(listOf(value)))
        assertTrue(compiled.sourceExact)
        assertNull(linear.checkMpsWitness(listOf(value + BigFraction.ONE)))
    }

    @Test
    fun `programmatic declaration ranges should remain explicit under caller defaults`() {
        val source = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1\nENDATA")
        val supplied = source.copy(variables = listOf(MpsVar("X", false, null, null)))
        val overrides = SemanticOverrides(
            undeclaredReals = BoundsOverride(upper = BoundOverride.Value(SemanticRational.ONE)),
        )

        val linear = assertNotNull(supplied.toLinearSourceProblem(overrides))

        assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(-100))))
        assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(100))))
    }

    @Test
    fun `programmatic finite real bounds should not use the text infinity convention`() {
        val source = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1\nENDATA", zeroTolerance)
            .copy(variables = listOf(MpsVar("X", false, 1e21, null)))

        val linear = assertNotNull(source.toLinearSourceProblem(
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        ))

        val endpoint = checkNotNull(BigFraction.ofDouble(1e21))
        assertNotNull(linear.checkMpsWitness(listOf(endpoint)))
        assertNull(linear.checkMpsWitness(listOf(BigFraction.ZERO)))
    }

    @Test
    fun `declared range defaults should apply to parsed unranged declarations`() {
        val source = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1\nENDATA").copy(
            declaredSemantics = mpsSemantics.copy(undeclaredReals = UndeclaredRealBounds(lower = SemanticRational.ONE)),
        )

        val compiled = source.toProblem()

        val linear = assertNotNull(source.toLinearSourceProblem())
        assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ONE)))
        assertNull(linear.checkMpsWitness(listOf(BigFraction.ZERO)))
        assertSame(source.declaredSemantics, compiled.semantics.declared)
    }

    @Test
    fun `copying a parsed model should preserve unranged declaration origins`() {
        val source = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1\nENDATA")
        val overrides = SemanticOverrides(undeclaredReals = BoundsOverride(lower = BoundOverride.Open))

        val copied = source.copy()
        val compiled = copied.toProblem(semanticOverrides = overrides)

        val linear = assertNotNull(copied.toLinearSourceProblem(overrides))
        assertNotNull(linear.checkMpsWitness(listOf(BigFraction.MINUS_ONE)))
        assertEquals(UndeclaredRealBounds(lower = SemanticRational.ZERO), compiled.semantics.declared.undeclaredReals)
        assertNull(assertNotNull(source.toLinearSourceProblem()).checkMpsWitness(listOf(BigFraction.MINUS_ONE)))
    }

    @Test
    fun `indicator lowering should use effective unranged declarations and retain source guards`() {
        val source = Mps.parse(
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 0\n" +
                " M1 'MARKER' 'INTEND'\n X COST 1 R 1\nINDICATORS\n IF R I 1\nENDATA",
        )
        val overrides = SemanticOverrides(
            undeclaredIntegers = BoundsOverride(upper = BoundOverride.Value(2L)),
            undeclaredReals = BoundsOverride(lower = BoundOverride.Open),
        )

        val linear = assertNotNull(source.toLinearSourceProblem(overrides))

        assertEquals(BigFraction.MINUS_ONE,
            assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(2), BigFraction.MINUS_ONE))).objective)
        assertNull(linear.checkMpsWitness(listOf(BigFraction.ONE, BigFraction.MINUS_ONE)))
    }

    @Test
    fun `a default parsed source should declare binary64 authority before lowering`() {
        val source = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 0.1\nENDATA")

        val compiled = source.toProblem()

        assertEquals(SourceFormat.MPS, source.declaredSemantics.format)
        assertEquals(NumericAuthority.BINARY64_LITERALS, source.declaredSemantics.numericAuthority)
        assertEquals(source.declaredSemantics, compiled.semantics.declared)
        assertSame(compiled.semantics, compiled.model.semantics)
        assertTrue(compiled.semantics.relaxesFeasibility)
    }

    @Test
    fun `inapplicable overrides should fail before lowering`() {
        val source = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1\nENDATA")

        assertFailsWith<IllegalArgumentException> {
            source.toProblem(semanticOverrides = SemanticOverrides(floats = FloatSemantics.Continuous))
        }
    }

    @Test
    fun `unsupported source policies should be rejected rather than retained as ignored metadata`() {
        val source = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1\nENDATA")
        val policies = listOf(
            mpsSemantics.copy(format = SourceFormat.SMTLIB),
            mpsSemantics.copy(numericAuthority = NumericAuthority.RATIONAL_LITERALS),
            mpsSemantics.copy(feasibilityTolerance = null),
            mpsSemantics.copy(floats = FloatSemantics.Continuous),
            mpsSemantics.copy(undeclaredIntegers = null),
            mpsSemantics.copy(undeclaredReals = null),
            mpsSemantics.copy(pinAbsentOptionalValues = true),
        )

        for (policy in policies) {
            assertFailsWith<IllegalArgumentException> { source.copy(declaredSemantics = policy) }
        }
    }

    @Test
    fun `relative bound slack should use the source bound magnitude without an absolute floor`() {
        val source = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 0\nBOUNDS\n LO B X 0.1\nENDATA")
        val relative = SourceTolerance(relative = SemanticRational.of(BIG_ONE, bigIntOf(10)))
        val linear = assertNotNull(source.toLinearSourceProblem(SemanticOverrides(feasibilityTolerance = relative)))

        assertNotNull(linear.checkMpsWitness(listOf(checkNotNull(BigFraction.ofDouble(0.095)))))
        assertNull(linear.checkMpsWitness(listOf(checkNotNull(BigFraction.ofDouble(0.085)))))
    }

    @Test
    fun `absolute and relative tolerance should independently control row acceptance`() {
        val text = "ROWS\n N COST\n E R\nCOLUMNS\n X COST 0.1 R 1\nRHS\n RHS R 100\nENDATA"
        val cases = listOf(
            SourceTolerance() to false,
            SourceTolerance(absolute = SemanticRational.ONE) to true,
            SourceTolerance(relative = SemanticRational.of(BIG_ONE, bigIntOf(100))) to true,
        )

        for ((policy, accepted) in cases) {
            val model = Mps.parse(text, SemanticOverrides(feasibilityTolerance = policy))
            val linear = assertNotNull(model.toLinearSourceProblem())
            val values = listOf(assertNotNull(BigFraction.ofDouble(99.5)))
            assertEquals(policy, linear.semantics.effective.feasibilityTolerance)
            val witness = linear.checkMpsWitness(values)
            if (accepted) {
                assertFalse(assertNotNull(witness, "$policy").exact, "$policy")
                assertEquals(assertNotNull(BigFraction.ofDouble(0.1)) * values.single(), witness.objective)
            } else {
                assertNull(witness, "$policy")
            }
        }
    }

    @Test
    fun `default row slack should not grow with cancelling term magnitudes`() {
        val source = Mps.parse("ROWS\n N COST\n E R\nCOLUMNS\n X R 1\n Y R -1\nRHS\n RHS R 0\nENDATA")
        val tenMillionth = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000))
        val relative = SemanticOverrides(feasibilityTolerance = SourceTolerance(tenMillionth, tenMillionth))
        val values = listOf(BigFraction.ofLong(1_000_000_000L), BigFraction.ofLong(999_999_850L))

        for ((overrides, accepted) in listOf(SemanticOverrides() to false, relative to true)) {
            val linear = assertNotNull(source.toLinearSourceProblem(overrides))

            assertEquals(accepted, linear.checkMpsWitness(values) != null, "$overrides")
        }
    }

    @Test
    fun `zero tolerance should retain decimals and reject a rounded equality point`() {
        val source = Mps.parse(
            "ROWS\n N COST\n E R\nCOLUMNS\n X R 3.0000000000000001\nRHS\n RHS R 1\nENDATA",
            zeroTolerance,
        )
        val compiled = source.toProblem()

        assertTrue(compiled.sourceExact)
        assertFalse(compiled.semantics.relaxesFeasibility)
        assertNull(assertNotNull(source.toLinearSourceProblem())
            .checkMpsWitness(listOf(BigFraction.ofLong(3).reciprocal())))
    }

    @Test
    fun `positive tolerance should apply even when lowering retains exact source numbers`() {
        val source = Mps.parse("ROWS\n N COST\n E R\nCOLUMNS\n X R 1\nRHS\n RHS R 1\nENDATA")
        val compiled = source.toProblem()
        val linear = assertNotNull(source.toLinearSourceProblem())
        val value = BigFraction.ONE - BigFraction.of(BIG_ONE, bigIntOf(100_000_000))

        val witness = assertNotNull(linear.checkMpsWitness(listOf(value)))

        assertTrue(compiled.sourceExact)
        assertFalse(witness.exact)
        val rounded = assertNotNull(BigFraction.ofDouble(value.toDouble()))
        assertFalse(assertNotNull(linear.checkMpsWitness(listOf(rounded))).exact)
        assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ONE)))
    }

    @Test
    fun `an equality point can be exact under binary64 source authority`() {
        val source = Mps.parse(
            "ROWS\n N COST\n E R\nCOLUMNS\n X COST 0.10000000000000000001 R 3\nRHS\n RHS R 1\nENDATA",
        )

        val compiled = source.toProblem()
        val witness = assertNotNull(assertNotNull(source.toLinearSourceProblem())
            .checkMpsWitness(listOf(BigFraction.ofLong(3).reciprocal())))

        assertTrue(compiled.sourceExact)
        assertTrue(witness.exact)
    }

    @Test
    fun `indicator lowering should retain the caller tolerance`() {
        val source = Mps.parse(
            "ROWS\n N COST\n E R\nCOLUMNS\n X R 1\n I COST 0\nRHS\n RHS R 1\n" +
                "BOUNDS\n BV B I\nINDICATORS\n IF R I 1\nENDATA",
        )
        val policy = SourceTolerance(absolute = SemanticRational.ONE)
        val overrides = SemanticOverrides(feasibilityTolerance = policy)
        val compiled = source.toProblem(semanticOverrides = overrides)

        val witness = assertNotNull(assertNotNull(source.toLinearSourceProblem(overrides))
            .checkMpsWitness(listOf(BigFraction.ZERO, BigFraction.ONE)))

        assertEquals(policy, compiled.semantics.effective.feasibilityTolerance)
        assertFalse(witness.exact)
    }

    @Test
    fun `large tolerance should never relax integer integrality`() {
        val source = assertNotNull(Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 0\nBOUNDS\n BV B X\nENDATA")
            .toLinearSourceProblem(SemanticOverrides(
                feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ONE),
            )))

        assertNull(source.checkMpsWitness(listOf(BigFraction.ofLong(2).reciprocal())))
    }

    @Test
    fun `large tolerance should never widen a declared binary column beyond zero and one`() {
        val text = """
            ROWS
             N COST
            COLUMNS
             X COST -1
            BOUNDS
             BV B X
            ENDATA
        """.trimIndent()
        val source = assertNotNull(Mps.parse(text)
            .toLinearSourceProblem(SemanticOverrides(
                feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ONE),
            )))

        assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO)))
        assertNotNull(source.checkMpsWitness(listOf(BigFraction.ONE)))
        assertNull(source.checkMpsWitness(listOf(BigFraction.MINUS_ONE)))
        assertNull(source.checkMpsWitness(listOf(BigFraction.ofLong(2))))
    }

    @Test
    fun `float checking should preserve wide integer coordinates`() {
        val source = assertNotNull(Mps.parse(
            "ROWS\n E R\nCOLUMNS\n X R 1\nRHS\n RHS R 9007199254740993\n" +
                "BOUNDS\n LI B X 0\n UI B X 9007199254740994\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        ).toLinearSourceProblem())

        assertNotNull(source.checkMpsWitness(listOf(BigFraction.ofLong(9_007_199_254_740_993L))))
        assertNull(source.checkMpsWitness(listOf(BigFraction.ofLong(9_007_199_254_740_992L))))
    }

    @Test
    fun `cancelled source checks should withhold an otherwise valid point`() {
        val source = assertNotNull(
            Mps.parse("ROWS\n E R\nCOLUMNS\n X R 1\nRHS\n RHS R 1\nENDATA").toLinearSourceProblem(),
        )
        val stop = ExecutionControl { true }

        assertNull(source.checkMpsWitness(listOf(BigFraction.ONE), stop))
    }

    @Test
    fun `cancellation during source checking should withhold a partial witness`() {
        val source = assertNotNull(
            Mps.parse("ROWS\n E R\nCOLUMNS\n X R 1\nRHS\n RHS R 1\nENDATA").toLinearSourceProblem(),
        )
        // The row scale is fixed per source; building it first leaves every charge below to the point check.
        source.toleranceRowScale(ExecutionControl.Never)
        var charged = 0L
        val meter = WorkMeter { charged += it }
        val stop = object : ExecutionControl() {
            override val accounting: WorkMeter get() = meter
            override fun isCancelled(): Boolean = charged >= 3L
        }

        assertNull(source.checkMpsWitness(listOf(BigFraction.ONE), stop))
    }

    @Test
    fun `cancellation in row activity should use original decimal coefficients`() {
        val source = assertNotNull(Mps.parse(
            "ROWS\n E R\nCOLUMNS\n X R 10000000000000001\n Y R -10000000000000000\nRHS\n RHS R 0\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        ).toLinearSourceProblem())

        assertNull(source.checkMpsWitness(listOf(BigFraction.ONE, BigFraction.ONE)))
        assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO, BigFraction.ZERO)))
    }

    @Test
    fun `a bound beyond binary64 should read as an absent bound`() {
        val source = assertNotNull(Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n X COST 1\nBOUNDS\n UP B X 1e400\nENDATA",
        ).toLinearSourceProblem())

        assertNull(source.variables.single().upper)
    }

    @Test
    fun `the infinite bound threshold should decide which bounds are absent`() {
        val model = Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 1\nBOUNDS\n UP B X 1e25\nENDATA")
        val raised = SemanticOverrides(magnitudes = SourceMagnitudes(powerOfTen(30)))

        val declared = assertNotNull(model.toLinearSourceProblem())
        val widened = assertNotNull(model.toLinearSourceProblem(raised))

        assertNull(declared.variables.single().upper)
        assertEquals(SemanticRational.fromFraction(assertNotNull(BigFraction.ofDouble(1e25))),
            widened.variables.single().upper)
    }

    @Test
    fun `a constraint coefficient within the small threshold should leave its row`() {
        val model = Mps.parse(
            "ROWS\n N COST\n L R\nCOLUMNS\n X COST 1 R -1\n Y COST 1 R -1e-16\n Z R 0\nRHS\n RHS R 1\nENDATA",
        )

        val source = assertNotNull(model.toLinearSourceProblem())

        assertEquals(listOf(0), source.rows.single().terms.map { it.column })
    }

    @Test
    fun `a constraint coefficient reaching the large threshold should be rejected`() {
        for (coefficient in listOf("1e100", "-1e100")) {
            val model = Mps.parse("ROWS\n N COST\n L R\nCOLUMNS\n X COST 1 R $coefficient\nRHS\n RHS R 1\nENDATA")

            assertFailsWith<MpsLoweringException>(coefficient) { model.toLinearSourceProblem() }
        }
    }

    @Test
    fun `objective coefficients should be read as written beside the coefficient thresholds`() {
        val model = Mps.parse(
            "ROWS\n N COST\n L R\nCOLUMNS\n X COST 1e100 R 1\n Y COST 1e-20 R 1\nRHS\n RHS R 1\nENDATA",
        )

        val source = assertNotNull(model.toLinearSourceProblem())

        assertEquals(listOf(0, 1), assertNotNull(source.objective).terms.map { it.column })
    }

    @Test
    fun `a zero feasibility tolerance should keep every constraint coefficient`() {
        val model = Mps.parse(
            "ROWS\n N COST\n L R\nCOLUMNS\n X COST 1 R 1e100\n Y COST 1 R 1e-20\nRHS\n RHS R 1\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        )

        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

        val source = assertNotNull(model.toLinearSourceProblem(exact))

        assertEquals(listOf(0, 1), source.rows.single().terms.map { it.column })
    }

    private fun powerOfTen(exponent: Int): SemanticRational =
        SemanticRational.of(parseBigInt("1" + "0".repeat(exponent)))
}
