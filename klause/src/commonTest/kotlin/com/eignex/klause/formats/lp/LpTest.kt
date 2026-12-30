package com.eignex.klause.formats.lp

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SemanticRational.Companion.ofLong
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.semantic
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.checkLinearSourceWitness
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpTest {
    private fun LpModel.preparedLinear(): LinearSourceProblem {
        val ready = assertIs<DeferredSourceOutcome.Ready>(prepare(ProblemSettings()))
        return assertIs<LinearSourceProblem>(ready.attachment.originalSource)
    }

    private fun LpModel.preparedQuadratic(): QuadraticSourceProblem {
        val ready = assertIs<DeferredSourceOutcome.Ready>(prepare(ProblemSettings()))
        return assertIs<QuadraticSourceProblem>(ready.attachment.originalSource)
    }

    @Test
    fun `compact general constraint calls should preserve indexed column names`() {
        val source = Lp.parse(
            """
            Subject To
            General Constraints
              y = MAX(x,z)
              w = NORM(1)(y,x(1))
            End
            """.trimIndent(),
        ).preparedLinear()

        assertEquals(listOf("y", "x", "z", "w", "x(1)"), source.variables.map { it.name })
    }

    @Test
    fun `a fixed positive base should allow a variable exponent under numerical tolerance`() {
        val model = Lp.parse(
            """
            Subject To
            Bounds
                base = 2
                1 <= degree <= 2
            Generals
                base
            Nonlinear Objective
                ( POW , -1 , -1 ) ( VARIABLE , base , 0 ) ( VARIABLE , degree , 0 )
            End
            """.trimIndent(),
        )

        assertNotNull(model.preparedQuadratic())
    }

    @Test
    fun `a real zero exponent should stay fixed under relative only tolerance`() {
        val tolerance = SourceTolerance(SemanticRational.ZERO, SemanticRational.of(bigIntOf(1), bigIntOf(16)))
        val model = Lp.parse(
            """
            Subject To
            Bounds
                -2 <= x <= -1
                degree = 0
            Nonlinear Objective
                ( POW , -1 , -1 ) ( VARIABLE , x , 0 ) ( VARIABLE , degree , 0 )
            End
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = tolerance),
        )

        assertNotNull(model.preparedQuadratic())
    }

    @Test
    fun `declaration slack that admits a second integer should keep a power exponent variable`() {
        val tolerance = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(4)), SemanticRational.ZERO)
        fun parse(base: String) = Lp.parse(
            """
            Subject To
            Bounds
                $base
                1.5 <= degree <= 2.75
            Generals
                degree
            Nonlinear Objective
                ( POW , -1 , -1 ) ( VARIABLE , x , 0 ) ( VARIABLE , degree , 0 )
            End
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = tolerance),
        )

        assertFailsWith<IllegalArgumentException> { parse("-2 <= x <= -1").prepare(ProblemSettings()) }
        parse("1 <= x <= 2").prepare(ProblemSettings())
    }

    @Test
    fun `a nonlinear general constraint should allow an unlabeled function attribute record next`() {
        val model = Lp.parse(
            """
            Subject To
            General Constraints
                y = NL : ( VARIABLE , x , -1 )
                ( FuncPieceError = 0.00001 ) z = SIN ( x )
            End
            """.trimIndent(),
        )

        assertEquals(listOf("y", "x", "z"), model.preparedQuadratic().variables.map { it.name })
    }

    @Test
    fun `a nonlinear LP objective should preserve the affine objective and direction`() {
        val source = Lp.parse(
            """
            Maximize
                2 x + 3
            Subject To
            Nonlinear Objective
                ( SQUARE , -1 , -1 ) ( VARIABLE , x , 0 )
            End
            """.trimIndent(),
        ).preparedQuadratic()

        val objective = assertNotNull(source.linearized.objective)
        assertEquals(ObjectiveSense.MAXIMIZE, objective.sense)
        assertEquals(ofLong(3), objective.constant)
        assertEquals(listOf(LinearSourceTerm(0, ofLong(2)), LinearSourceTerm(1, ofLong(1))), objective.terms)
    }

    @Test
    fun `nonlinear LP rows should keep their names and closed sides`() {
        val model = Lp.parse(
            """
            Subject To
                linear: x >= 0
            Nonlinear Constraints
                upper: ( SQUARE , -1 , -1 ) ( VARIABLE , x , 0 ) <= 9
                ( VARIABLE , x , -1 ) = 2
            End
            """.trimIndent(),
        )

        val rows = model.preparedQuadratic().linearized.rows
        assertEquals(listOf("linear", "upper", "c1"), model.rowNames)
        assertEquals(listOf(ofLong(0) to null, null to ofLong(9), ofLong(2) to ofLong(2)),
            rows.map { it.lower to it.upper })
    }

    @Test
    fun `a nonlinear LP tree should reject a node after its parent subtree closes`() {
        fun parse(leaves: String) = Lp.parse(
            """
            Subject To
            General Constraints
                z = NL : ( PLUS , -1 , -1 ) ( PLUS , -1 , 0 ) $leaves
            End
            """.trimIndent(),
        )

        assertFailsWith<LpFormatException> { parse("( VARIABLE , x , 0 ) ( CONSTANT , 1 , 1 )") }
        parse("( VARIABLE , x , 1 ) ( CONSTANT , 1 , 0 )")
    }

    @Test
    fun `a multiline objective should retain its offset and combine repeated terms`() {
        val source = Lp.parse(
            """
            Maximize
                profit: 2E+0x(a,1) + 3
                  - .5 x(a,1) \ trailing comment
            Subject To
            End
            """.trimIndent(),
        ).preparedLinear()

        val objective = assertNotNull(source.objective)
        assertEquals(ObjectiveSense.MAXIMIZE, objective.sense)
        assertEquals(listOf(LinearSourceTerm(0, SemanticRational.of(bigIntOf(3), bigIntOf(2)))), objective.terms)
        assertEquals(ofLong(3), objective.constant)
        assertEquals("x(a,1)", source.variables.single().name)
    }

    @Test
    fun `ranged and equality rows should retain both closed sides`() {
        val model = Lp.parse(
            """
            s.t.
              interval: 3 >= 2 x
                - y >= -4
              tie: y = 1
              -x <= 8
            End
            """.trimIndent(),
        )

        val source = model.preparedLinear()
        assertEquals(listOf("interval", "tie", "c1"), model.rowNames)
        assertEquals(listOf(ofLong(-4), ofLong(1), null), source.rows.map { it.lower })
        assertEquals(listOf(ofLong(3), ofLong(1), ofLong(8)), source.rows.map { it.upper })
    }

    @Test
    fun `an indented unlabeled row should remain separate after a numeric right side`() {
        val source = Lp.parse(
            """
            Subject To
              loose: 1 <= 2
                x <= 4
            End
            """.trimIndent(),
        ).preparedLinear()

        assertEquals(listOf(ofLong(1), ofLong(4)), source.rows.map { it.upper })
        assertEquals(listOf(null, null), source.rows.map { it.lower })
    }

    @Test
    fun `a quadratic ranged row should retain its affine and signed product terms`() {
        val model = Lp.parse(
            """
            Subject To
              row: 1 <= 2 x
                - [ x * y
                  + 2 y * x ] <= 4
            End
            """.trimIndent(),
        )

        val row = model.preparedQuadratic().linearized.rows.single()
        assertEquals(listOf(LinearSourceTerm(0, ofLong(2)), LinearSourceTerm(2, ofLong(-3))), row.terms)
        assertEquals(ofLong(1), row.lower)
        assertEquals(ofLong(4), row.upper)
    }

    @Test
    fun `an indicator should reject a quadratic row`() {
        assertFailsWith<LpFormatException> {
            Lp.parse("Subject To\n  b = 1 -> [ x^2 ] <= 4\nEnd\n")
        }
    }

    @Test
    fun `open and integer bounds should retain LP declaration defaults`() {
        val source = Lp.parse(
            """
            Subject To
            Bounds
                x free
                y <= +inf
                -inf <= z <= -2
                3 <= u
                u <= 20
                b = 1
            Generals
                g u
            Binary
                b
            End
            """.trimIndent(),
        ).preparedLinear()

        assertEquals(
            listOf(
                LinearSourceVariable("x", false),
                LinearSourceVariable("y", false, ofLong(0)),
                LinearSourceVariable("z", false, upper = ofLong(-2)),
                LinearSourceVariable("u", true, ofLong(3), ofLong(20)),
                LinearSourceVariable("b", true, ofLong(1), ofLong(1)),
                LinearSourceVariable("g", true, ofLong(0)),
            ),
            source.variables,
        )
    }

    @Test
    fun `an indicator should guard only its own row and declare a binary coordinate`() {
        val source = Lp.parse(
            """
            Subject To
                stop: b = 0 -> x <= 2
                must: x >= 1
            End
            """.trimIndent(),
        ).preparedLinear()

        assertEquals(listOf(LinearSourceIndicator(0, whenOne = false), null), source.rows.map { it.indicator })
        assertEquals(LinearSourceVariable("b", true, ofLong(0), ofLong(1)), source.variables.first())
    }

    @Test
    fun `an indicator should accept a general integer bounded to zero and one`() {
        val source = Lp.parse(
            """
            Subject To
                stop: b = 0 -> x <= 2
            Bounds
                0 <= b <= 1
            General
                b
            End
            """.trimIndent(),
        ).preparedLinear()

        assertTrue(0 in source.binaryColumns)
    }

    @Test
    fun `an indicator should reject a general integer admitting another value`() {
        val error = assertFailsWith<LpFormatException> {
            Lp.parse(
                """
                Subject To
                    stop: b = 0 -> x <= 2
                Bounds
                    0 <= b <= 2
                General
                    b
                End
                """.trimIndent(),
            )
        }

        assertTrue("'b'" in error.message.orEmpty(), error.message)
    }

    @Test
    fun `an exact parse should retain integers beyond the binary64 consecutive range`() {
        val source = Lp.parse(
            """
            Subject To
              x = 9007199254740993
            End
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        ).preparedLinear()

        assertEquals(NumericAuthority.DECIMAL_LITERALS, source.semantics.declared.numericAuthority)
        assertEquals(ofLong(9_007_199_254_740_993L), source.rows.single().lower)
    }

    @Test
    fun `a quadratic objective without its divisor should be rejected`() {
        val source = "Minimize\n [ x ^ 2 ]\nSubject To\nEnd"

        assertFailsWith<LpFormatException> { Lp.parse(source) }
        Lp.parse(source.replace("]", "] / 2"))
    }

    @Test
    fun `a malformed logarithm base should be rejected`() {
        for (operation in listOf("LOG_2.0.0", "LOG_abc", "LOG_", "LOG_.", "LOG_2e")) {
            assertFailsWith<LpFormatException> {
                Lp.parse(
                    """
                    Subject To
                    General Constraints
                        y = $operation ( x )
                    End
                    """.trimIndent(),
                )
            }
        }
    }

    @Test
    fun `a semi integer column should preserve integrality and semi range in either section order`() {
        val sections = listOf(
            """
            Generals
              x
            Semi-Continuous
              x
            """.trimIndent(),
            """
            Semi-Continuous
              x
            Generals
              x
            """.trimIndent(),
        )
        for (declaration in sections) {
            val source = Lp.parse(
                """
                Subject To
                Bounds
                  2 <= x <= 3
                $declaration
                End
                """.trimIndent(),
            ).preparedLinear()

            assertEquals(listOf(LinearSourceVariable("x", true, ofLong(0), ofLong(3))), source.variables)
            val semi = assertIs<LinearSourceExtension.SemiRange>(source.extensions.single())
            assertEquals(0, semi.column)
            assertEquals(ofLong(2), semi.lower)
            assertEquals(ofLong(3), semi.upper)
            for (valid in listOf(0L, 2L, 3L)) {
                assertIs<LinearSourceCheck.Accepted>(
                    checkLinearSourceWitness(source, listOf(BigFraction.ofLong(valid)), ExecutionControl.Never),
                )
            }
            for (invalid in listOf(BigFraction.ONE, BigFraction.of(bigIntOf(5), bigIntOf(2)))) {
                assertIs<LinearSourceCheck.Rejected>(
                    checkLinearSourceWitness(source, listOf(invalid), ExecutionControl.Never),
                )
            }
        }
    }

    @Test
    fun `a column declared in both binary and generals should remain binary`() {
        val sections = listOf(
            """
            Subject To
            Binary
              b
            Generals
              b
            End
            """.trimIndent(),
            """
            Subject To
            Generals
              b
            Binary
              b
            End
            """.trimIndent(),
        )
        for (input in sections) {
            val source = Lp.parse(input).preparedLinear()

            assertEquals(listOf(LinearSourceVariable("b", true, ofLong(0), ofLong(1))), source.variables)
            assertTrue(0 in source.binaryColumns)
        }
    }

    @Test
    fun `a column declared in both binary and semi continuous should be rejected`() {
        val sections = listOf(
            """
            Subject To
            Binary
              x
            Semi-Continuous
              x
            End
            """.trimIndent(),
            """
            Subject To
            Semi-Continuous
              x
            Binary
              x
            End
            """.trimIndent(),
        )
        for (input in sections) {
            assertFailsWith<LpFormatException> { Lp.parse(input) }
        }
    }

    @Test
    fun `a missing end marker should be rejected`() {
        assertFailsWith<LpFormatException> { Lp.parse("Subject To\n x >= 2") }
    }

    @Test
    fun `cancelling LP piecewise and ordered set preparation should leave the model reusable`() {
        val points = (0..64).joinToString(" ") { "($it, ${it * 2})" }
        val sosMembers = (64 downTo 1).joinToString(" ") { "s$it:$it" }
        val model = Lp.parse(
            """
            Maximize
                y
            Subject To
                x = 10
            General Constraints
                y = PWL ( x ) : $points
            SOS
                order: S1:: $sosMembers
            End
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        )
        var polls = 0
        val cancelled = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
            maximize = true,
            cancellation = ExecutionControl { ++polls >= 20 },
        )
        val declined = assertDeclined(SourceSetup.execute(SourceExecutionRequest(cancelled)))
        assertEquals(TerminationReason.Cancelled, declined)

        val ready = assertIs<DeferredSourceOutcome.Ready>(model.prepare(ProblemSettings()))
        val linear = assertIs<LinearSourceProblem>(ready.attachment.originalSource)
        assertEquals(2, linear.extensions.size)
    }

    @Test
    fun `a logical general constraint should promote a wide general column used as an indicator guard`() {
        val source = Lp.parse(
            """
            Subject To
                stop: b = 1 -> x <= 2
            Bounds
                0 <= b <= 5
            Generals
                b
            General Constraints
                b = AND ( a )
            End
            """.trimIndent(),
        ).preparedLinear()

        assertTrue(0 in source.binaryColumns)
        assertEquals(ofLong(0), source.variables[0].lower)
        assertEquals(ofLong(1), source.variables[0].upper)
    }

    @Test
    fun `repeated row terms should keep their authored activities for relative tolerance`() {
        val tolerance = SourceTolerance(
            SemanticRational.of(bigIntOf(1), bigIntOf(100)),
            SemanticRational.of(bigIntOf(1), bigIntOf(100)),
        )
        val continuous = Lp.parse(
            """
            Subject To
                cancel: x - x = 1
            Bounds
                x = 100
            End
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = tolerance),
        ).preparedLinear()

        assertEquals(
            listOf(LinearSourceTerm(0, ofLong(1)), LinearSourceTerm(0, ofLong(-1))),
            continuous.rows.single().terms,
        )
        assertIs<LinearSourceCheck.Accepted>(
            checkLinearSourceWitness(continuous, listOf(BigFraction.ofLong(100)), ExecutionControl.Never),
        )
        assertIs<LinearSourceCheck.Rejected>(
            checkLinearSourceWitness(continuous, listOf(BigFraction.ofLong(10)), ExecutionControl.Never),
        )

        val integer = Lp.parse(
            """
            Subject To
                cancel: x - x = 1
            Bounds
                x = 100
            Generals
                x
            End
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = tolerance),
        )
        val outcome = assertNotNull(
            SourceSetup.execute(
                SourceExecutionRequest(
                    prepareSource(SourceAttachment(integer, ProblemSettings()), engine = FiniteEngine.FIXED),
                    ExecutionOptions(),
                    nodeBudget = NodeBudget(100),
                ),
            ).linearSource,
        )
        assertEquals(LinearSourceConclusion.SATISFIABLE, outcome.conclusion)
    }

    @Test
    fun `repeated row terms should contribute to source row scaling`() {
        val tolerance = SourceTolerance(
            SemanticRational.of(bigIntOf(1), bigIntOf(1_000_000)),
            SemanticRational.ZERO,
        )
        val source = Lp.parse(
            """
            Subject To
                scaled: 1000000 x - 1000000 x = 1
            End
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = tolerance),
        ).preparedLinear()

        assertIs<LinearSourceCheck.Accepted>(
            checkLinearSourceWitness(source, listOf(BigFraction.ZERO), ExecutionControl.Never),
        )
    }

    @Test
    fun `exact LP parsing should accept decimal scales past one hundred thousand and fund expansion in prepare`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val source = Lp.parse(
            """
            Subject To
                tiny: 1e-100001 x = 1e-100001
            End
            """.trimIndent(),
            exact,
        ).preparedLinear()

        assertIs<LinearSourceCheck.Accepted>(
            checkLinearSourceWitness(source, listOf(BigFraction.ONE), ExecutionControl.Never),
        )
        assertIs<LinearSourceCheck.Rejected>(
            checkLinearSourceWitness(source, listOf(BigFraction.ZERO), ExecutionControl.Never),
        )

        val huge = Lp.parse(
            """
            Subject To
                tiny: 1e-5000000 x + 1e-5000000 x = 1e-5000000
            Bounds
                0 <= x <= 1e5000000
            End
            """.trimIndent(),
            exact,
        )
        var work = 0L
        val tight = ExecutionControl(Cancellation { work >= 1_000L }, WorkMeter { work += it })
        val outcome = assertIs<DeferredSourceOutcome.Declined>(huge.prepare(ProblemSettings(), tight))
        assertEquals(TerminationReason.Cancelled, outcome.reason)
    }

    @Test
    fun `numerical LP parsing should coalesce duplicate objective terms and tokenize variable named e`() {
        val source = Lp.parse(
            """
            Minimize
                2e + 1e308 x + 1e308 x - 1e308 x + 3 y - 3 y
            Subject To
                c1: 1e + 0 x + 2e+1 x <= 5
            End
            """.trimIndent(),
        ).preparedLinear()

        val objective = assertNotNull(source.objective)
        assertEquals(listOf(0, 1), objective.terms.map { it.column })
        assertEquals(SemanticRational.ofLong(2L), objective.terms[0].coefficient)
        assertEquals(assertNotNull(BigFraction.ofDouble(1e308)).semantic(),
            objective.terms[1].coefficient)
        assertEquals(listOf(0, 1), source.rows.single().terms.map { it.column })
        assertEquals(listOf(SemanticRational.ONE, SemanticRational.ofLong(20L)),
            source.rows.single().terms.map { it.coefficient })
    }

    @Test
    fun `numerical LP quadratic objective with an unbounded integer should find its optimum`() {
        val model = Lp.parse(
            """
            Minimize
             obj: - 6 x + [ 2 x ^ 2 ] / 2
            Subject To
             c1: x + y <= 7
            General
             x
            End
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )
        assertEquals(SourceArithmetic.NUMERICAL, invocation.arithmetic)

        val outcome = assertNotNull(
            SourceSetup.execute(SourceExecutionRequest(invocation)).linearSource,
        )

        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val incumbent = assertNotNull(outcome.incumbent)
        assertEquals(BigFraction.ofLong(3), incumbent.values[0])
        assertEquals(BigFraction.ofLong(-9), incumbent.objective)
    }

    @Test
    fun `numerical LP quadratic constraint with an unbounded integer should find its optimum`() {
        val model = Lp.parse(
            """
            Minimize
             obj: x + y
            Subject To
             q1: x + y - [ x * y ] <= -8
            General
             x
            End
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )
        assertEquals(SourceArithmetic.NUMERICAL, invocation.arithmetic)

        val outcome = assertNotNull(
            SourceSetup.execute(SourceExecutionRequest(invocation)).linearSource,
        )

        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val incumbent = assertNotNull(outcome.incumbent)
        assertEquals(BigFraction.ofLong(4), incumbent.values[0])
        assertTrue(abs(incumbent.values[1].toDouble() - 4.0) <= 1e-4, "y = ${incumbent.values[1]}")
        assertTrue(abs(assertNotNull(incumbent.objective).toDouble() - 8.0) <= 1e-4, "obj = ${incumbent.objective}")
    }
}
