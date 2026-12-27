package com.eignex.klause.formats.mps

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MpsLinearSourceTest {
    @Test
    fun `decimal rows and maximized objectives should retain their original units`() {
        val parsed = Mps.parse(
            "OBJSENSE\n MAX\nROWS\n N COST\n G R\nCOLUMNS\n" +
                " X COST 9007199254740993 R 0.2\nRHS\n RHS COST 0.7 R 0.3\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        )

        val source = assertNotNull(parsed.toLinearSourceProblem())

        assertEquals(NumericAuthority.DECIMAL_LITERALS, source.semantics.declared.numericAuthority)
        assertEquals(SemanticRational.of(BIG_ONE, bigIntOf(5)), source.rows.single().terms.single().coefficient)
        assertEquals(SemanticRational.of(bigIntOf(3), bigIntOf(10)), source.rows.single().lower)
        assertNull(source.rows.single().upper)
        val objective = assertNotNull(source.objective)
        assertEquals(ObjectiveSense.MAXIMIZE, objective.sense)
        assertEquals(SemanticRational.of(parseBigInt("9007199254740993")), objective.terms.single().coefficient)
        assertEquals(SemanticRational.of(bigIntOf(-7), bigIntOf(10)), objective.constant)
        assertEquals(mapOf("X" to 0), source.realVarNames)
    }

    @Test
    fun `caller defaults should replace only wholly unranged source declarations`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1\n M1 'MARKER' 'INTEND'\n" +
                " X COST 1\n Y COST 1\nBOUNDS\n UP B Y 5\nENDATA",
        )
        val third = SemanticRational.of(BIG_ONE, bigIntOf(3))
        val overrides = SemanticOverrides(
            undeclaredIntegers = BoundsOverride(BoundOverride.Value(Long.MIN_VALUE),
                BoundOverride.Value(Long.MAX_VALUE)),
            undeclaredReals = BoundsOverride(BoundOverride.Value(third), BoundOverride.Open),
        )

        val source = assertNotNull(parsed.toLinearSourceProblem(overrides))

        assertEquals(SemanticRational.ofLong(Long.MIN_VALUE), source.variables[0].lower)
        assertEquals(SemanticRational.ofLong(Long.MAX_VALUE), source.variables[0].upper)
        assertEquals(third, source.variables[1].lower)
        assertNull(source.variables[1].upper)
        assertEquals(SemanticRational.ZERO, source.variables[2].lower)
        assertEquals(SemanticRational.ofLong(5), source.variables[2].upper)
        assertEquals(mapOf("I" to 0), source.intVarNames)
        assertEquals(mapOf("X" to 0, "Y" to 1), source.realVarNames)
        assertEquals(0.0, parsed.variables[1].lower)
    }

    @Test
    fun `literal caller bounds should remain finite beyond the text infinity threshold`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n X COST 1\n Y COST 1\n" +
                "BOUNDS\n UP B Y 100000000000000000000\nENDATA",
        )
        val bound = SemanticRational.of(parseBigInt("1000000000000000000000000000000"))
        val overrides = SemanticOverrides(undeclaredReals = BoundsOverride(upper = BoundOverride.Value(bound)))

        val source = assertNotNull(parsed.toLinearSourceProblem(overrides))

        assertEquals(bound, source.variables[0].upper)
        assertNull(source.variables[1].upper)
    }

    @Test
    fun `source capture should retain coefficients after parsed array mutation`() {
        val parsed = Mps.parse("ROWS\n N COST\n L R\nCOLUMNS\n X COST 0.1 R 0.2\nRHS\n RHS R 0.3\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val source = assertNotNull(parsed.toLinearSourceProblem())

        parsed.objective.coeffs[0] = 7.0
        parsed.constraints[0].coeffs[0] = 9.0

        assertEquals(SemanticRational.of(BIG_ONE, bigIntOf(10)),
            assertNotNull(source.objective).terms.single().coefficient)
        assertEquals(SemanticRational.of(BIG_ONE, bigIntOf(5)), source.rows.single().terms.single().coefficient)
        val edited = assertNotNull(parsed.toLinearSourceProblem())
        assertEquals(SemanticRational.ofLong(7), assertNotNull(edited.objective).terms.single().coefficient)
        assertEquals(SemanticRational.ofLong(9), edited.rows.single().terms.single().coefficient)
    }

    @Test
    fun `guarded duplicate terms should retain their independent tolerance magnitudes`() {
        val parsed = MpsModel("duplicates", ObjectiveSense.MINIMIZE,
            MpsObjective("", intArrayOf(), doubleArrayOf(), 0.0),
            listOf(MpsVar("B", true, 0.0, 2.0), MpsVar("X", false, null, null)),
            listOf(MpsConstraint("R", intArrayOf(1, 1), doubleArrayOf(1.0, -1.0), null, 1.0,
                MpsIndicator(0, false))))

        val source = assertNotNull(parsed.toLinearSourceProblem())

        val row = source.rows.single()
        assertEquals(listOf(1, 1), row.terms.map { it.column })
        assertEquals(listOf(SemanticRational.ONE, SemanticRational.ofLong(-1)), row.terms.map { it.coefficient })
        assertEquals(0, assertNotNull(row.indicator).column)
        assertEquals(false, assertNotNull(row.indicator).whenOne)
        assertNull(source.objective)
    }

    @Test
    fun `numeric authority should follow the effective tolerance at parse time`() {
        val text = "ROWS\n N COST\n E R\nCOLUMNS\n X COST 0.1 R 0.2\nRHS\n RHS R 0.3\nENDATA"
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val relative = SemanticOverrides(feasibilityTolerance = SourceTolerance(relative = SemanticRational.ONE))

        val decimal = assertNotNull(Mps.parse(text, exact).toLinearSourceProblem())
        val binary = assertNotNull(Mps.parse(text, relative).toLinearSourceProblem())

        assertEquals(NumericAuthority.DECIMAL_LITERALS, decimal.semantics.effective.numericAuthority)
        assertEquals(NumericAuthority.BINARY64_LITERALS, binary.semantics.effective.numericAuthority)
        assertEquals(SemanticRational.of(BIG_ONE, bigIntOf(5)), decimal.rows.single().terms.single().coefficient)
        assertEquals(SemanticRational.fromFraction(assertNotNull(BigFraction.ofDouble(0.2))),
            binary.rows.single().terms.single().coefficient)
    }

    @Test
    fun `switching a parsed tolerance mode should require reparsing`() {
        val text = "ROWS\n N COST\nCOLUMNS\n X COST 0.1\nENDATA"
        val tolerant = SemanticOverrides()
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

        for ((parsedWith, captureWith) in listOf(tolerant to exact, exact to tolerant)) {
            val model = Mps.parse(text, parsedWith).copy(name = "copy")

            assertFailsWith<IllegalArgumentException> { model.toLinearSourceProblem(captureWith) }
        }
    }

    @Test
    fun `programmatic coefficients should retain their exact binary64 authority`() {
        val source = MpsModel("binary", ObjectiveSense.MINIMIZE,
            MpsObjective("COST", intArrayOf(0), doubleArrayOf(0.1), 0.0),
            listOf(MpsVar("X", false, null, null)), emptyList())

        val captured = assertNotNull(source.toLinearSourceProblem())

        assertEquals(source.declaredSemantics.numericAuthority, captured.semantics.declared.numericAuthority)
        val coefficient = assertNotNull(captured.objective).terms.single().coefficient
        assertEquals(BigFraction.ofDouble(0.1), BigFraction.of(coefficient.numerator, coefficient.denominator))
    }

    @Test
    fun `source tolerance should apply before decimal row normalization`() {
        val text = "ROWS\n N COST\n G R\nCOLUMNS\n X COST 0.1 R 0.3\nRHS\n RHS COST 0.7 R 1\nENDATA"
        val policy = SourceTolerance(absolute = SemanticRational.of(BIG_ONE, bigIntOf(5)))
        val source = assertNotNull(Mps.parse(text, SemanticOverrides(feasibilityTolerance = policy))
            .toLinearSourceProblem())

        val witness = assertNotNull(source.checkMpsWitness(listOf(BigFraction.ofLong(3))))

        assertFalse(witness.exact)
        val expected = assertNotNull(BigFraction.ofDouble(0.1)) * BigFraction.ofLong(3) -
            assertNotNull(BigFraction.ofDouble(0.7))
        assertEquals(expected, witness.objective)
        val exact = assertNotNull(Mps.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
            .toLinearSourceProblem())
        assertNull(exact.checkMpsWitness(listOf(BigFraction.ofLong(3))))
    }

    @Test
    fun `zero tolerance should retain admitted numerical finite completion`() {
        val text = "ROWS\n N COST\nCOLUMNS\n X COST 1\nBOUNDS\n UP B X 1\nENDATA"
        val policies = listOf(SemanticOverrides(), SemanticOverrides(feasibilityTolerance = SourceTolerance()))

        for (policy in policies) {
            val source = assertNotNull(Mps.parse(text, policy).toLinearSourceProblem())
            for (engine in listOf(FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH)) {
                val invocation = prepareSource(
                    SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, engine,
                )

                assertEquals(SourceExecutionKind.FINITE, invocation.executionKind)
            }
        }
    }

    @Test
    fun `interrupted source capture should withhold the entire neutral source`() {
        val parsed = Mps.parse("ROWS\n L R\nCOLUMNS\n X R 1\n Y R 1\nRHS\n RHS R 2\nENDATA")
        var charged = 0L
        val stop = ExecutionControl(Cancellation { charged >= 3L }, WorkMeter { charged += it })

        val captured = parsed.toLinearSourceProblem(cancellation = stop)

        assertNull(captured)
        assertTrue(charged >= 3L)
    }

    @Test
    fun `optimizing a declared binary column under large tolerance should stay within zero and one`() {
        val overrides = SemanticOverrides(feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ONE))
        val variants = listOf(
            """
            ROWS
             N COST
            COLUMNS
             x COST -1
            BOUNDS
             BV B x
            ENDATA
            """.trimIndent(),
            """
            ROWS
             N COST
            COLUMNS
             x COST -1
             1 COST 0
            BOUNDS
             BV B x 1
            ENDATA
            """.trimIndent(),
        )
        for (text in variants) {
            val source = assertNotNull(Mps.parse(text, overrides).toLinearSourceProblem())
            val invocation = prepareSource(SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE)

            val outcome = assertNotNull(SourceSetup.execute(SourceExecutionRequest(
                invocation, ExecutionOptions(), nodeBudget = NodeBudget(100),
            )).linearSource)

            assertTrue(0 in source.binaryColumns, text)
            assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion, text)
            assertEquals(BigFraction.MINUS_ONE, outcome.incumbent?.objective, text)
            assertEquals(BigFraction.ONE, outcome.incumbent?.values?.first(), text)
        }
    }

    @Test
    fun `exact MPS parsing should admit large decimal scales and fund expansion during preparation`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val valid = Mps.parse(
            """
            ROWS
             E R
            COLUMNS
             X R 1e-100001
            RHS
             RHS R 1e-100001
            ENDATA
            """.trimIndent(),
            exact,
        )
        val source = assertNotNull(valid.toLinearSourceProblem())
        assertNotNull(source.checkMpsWitness(listOf(BigFraction.ONE)))
        assertNull(source.checkMpsWitness(listOf(BigFraction.ZERO)))

        val huge = Mps.parse(
            """
            ROWS
             G R
            COLUMNS
             X R 1e-5000000
             X R 1e-5000000
            RHS
             RHS R 1e-5000000
            RANGES
             RNG R 1e-5000000
            ENDATA
            """.trimIndent(),
            exact,
        )
        var work = 0L
        val tight = ExecutionControl(Cancellation { work >= 1_000L }, WorkMeter { work += it })
        assertNull(huge.captureLinearSource(huge.semantics, tight))
    }

    @Test
    fun `numerical MPS parsing should preserve interleaved columns and exact duplicate summation`() {
        val text = """
            NAME          DUPES
            ROWS
             N  COST
             E  R1
             L  R2
            COLUMNS
                X  COST  1e308   R1  1e16
                Y  R1    2.0     R2  -0.5
                X  COST  1e308   R1  1.0
                X  COST  -1e308  R1  -1e16  $ trailing comment
                X  R2    3.0
                Y  COST  -2.25D0
            RHS
                RHS R1 5.0 R2 10.0
            ENDATA
        """.trimIndent()

        val model = Mps.parse(text)
        val source = assertNotNull(model.toLinearSourceProblem())

        assertEquals(listOf(0, 1), model.objective.indices.toList())
        assertEquals(listOf(1e308, -2.25), model.objective.coeffs.toList())
        assertEquals(listOf(0, 1), model.constraints[0].indices.toList())
        assertEquals(listOf(1.0, 2.0), model.constraints[0].coeffs.toList())
        assertEquals(listOf(1, 0), model.constraints[1].indices.toList())
        assertEquals(listOf(-0.5, 3.0), model.constraints[1].coeffs.toList())
        assertEquals(listOf(0, 1), source.rows[0].terms.map { it.column })
        assertEquals(SemanticRational.ONE, source.rows[0].terms[0].coefficient)
        val expectedObj = SemanticRational.fromFraction(assertNotNull(BigFraction.ofDouble(1e308)))
        val actualObj = assertNotNull(source.objective).terms[0].coefficient
        assertEquals(expectedObj, actualObj)
        assertEquals(expectedObj.hashCode(), actualObj.hashCode())
    }

    @Test
    fun `numerical MPS coefficient policy should match exact rational thresholds at binary64 boundaries`() {
        val smallDrop = 1e-16
        val smallKeep = smallDrop.nextUp()
        val largeReject = 1e100
        val largeKeep = largeReject.nextDown()

        val kept = MpsModel(
            "bounds", ObjectiveSense.MINIMIZE,
            MpsObjective("COST", intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), 0.0),
            listOf(MpsVar("X", false, 0.0, null), MpsVar("Y", false, 0.0, null), MpsVar("Z", false, 0.0, null)),
            listOf(MpsConstraint("R", intArrayOf(0, 1, 2), doubleArrayOf(smallDrop, smallKeep, largeKeep), null, 1.0)),
        )
        val captured = assertNotNull(kept.captureLinearSource(kept.semantics, ExecutionControl.Never))
        assertEquals(1L, captured.droppedCoefficients)
        assertEquals(listOf(1, 2), captured.source.rows.single().terms.map { it.column })

        val rejected = MpsModel(
            "reject", ObjectiveSense.MINIMIZE,
            MpsObjective("COST", intArrayOf(0), doubleArrayOf(1.0), 0.0),
            listOf(MpsVar("X", false, 0.0, null)),
            listOf(MpsConstraint("R", intArrayOf(0), doubleArrayOf(largeReject), null, 1.0)),
        )
        assertFailsWith<MpsLoweringException> { rejected.toLinearSourceProblem() }
    }
}
