package com.eignex.klause.formats.nl

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SemanticRational.Companion.ofLong
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.LinearSourceConclusion
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.PreparedLinearSource
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.check
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.io.ByteSource
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.exp
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class AmplNlTest {
    private fun AmplNlModel.preparedSource(): SourceSemanticsOwner =
        assertIs<DeferredSourceOutcome.Ready>(prepare(ProblemSettings())).attachment.originalSource

    @Test
    fun `a numerical count should use exact truth at the comparison boundary`() {
        val source = prepareExpression("o59\n1\no29\nv0\nn1", "4 0", "0 0 2")
        val atBoundary = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))
        val aboveBoundary = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.00000001))

        assertIs<LinearSourceCheck.Accepted>(source.check(atBoundary, ExecutionControl.Never))
        assertEquals(LinearSourceCheck.Rejected, source.check(aboveBoundary, ExecutionControl.Never))
    }

    @Test
    fun `a numerical numberof should preserve repeated operands`() {
        val source = prepareExpression("o60\n3\nn1\nv0\nv0", "4 2", "0 0 2")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical numberof objective should retain its source optimum`() {
        val header = """
            g3 1 1 0
             1 0 1 0 0
             0 1
             0 0
             0 1 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
        """.trimIndent()
        val body = "o60\n2\nn1\nv0\nb\n0 0 2"

        for ((sense, value) in listOf(0 to 0L, 1 to 1L)) {
            val model = AmplNl.parse("$header\nO0 $sense\n$body")
            val invocation = SourceSetup.prepare(SourceSetupRequest(
                SourceAttachment(model, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
                maximize = sense == 1,
            ))

            val result = assertNotNull(SourceSetup.execute(SourceExecutionRequest(invocation)).linearSource)

            assertEquals(LinearSourceConclusion.OPTIMAL, result.conclusion)
            assertEquals(BigFraction.ofLong(value), result.incumbent?.objective)
        }
    }

    @Test
    fun `a numerical conditional should use only the selected branch value`() {
        val source = prepareExpression("o35\no29\nv0\nn0\nn7\nn11", "4 11", "0 -2 2")
        val negative = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(-1.0))
        val positive = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(negative, ExecutionControl.Never))
        assertEquals(LinearSourceCheck.Rejected, source.check(positive, ExecutionControl.Never))
    }

    @Test
    fun `a numerical conditional should permit a zero divisor in an inactive nested branch`() {
        val source = prepareExpression("o35\no29\nv0\nn0\no35\no28\nv0\nn0\no3\nn6\nv0\nn5\nn7", "4 7", "0 -2 2")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical conditional should reject a zero divisor in the selected branch`() {
        val source = prepareExpression("o35\no28\nv0\nn0\no3\nn0\nv0\nn0", "4 0", "0 -2 2")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0))

        assertEquals(LinearSourceCheck.Rejected, source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical disjunction should skip an undefined quotient after a true quotient comparison`() {
        val first = "o24\nv0\nn0"
        val second = "o24\no3\nn6\nv0\nn3"
        val last = "o29\no3\nn1\no1\nv0\nn2\nn0"
        val source = prepareNumericalSource(AmplNl.parse(logicalModel("o71\n3\n$first\n$second\n$last")))
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(2.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical conditional should stop when condition checking is cancelled`() {
        val source = prepareExpression("o35\no29\nv0\nn0\nn7\nn11", "4 11", "0 -2 2")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))
        var polls = 0

        val result = source.check(point, ExecutionControl { ++polls >= 3 })

        assertEquals(LinearSourceCheck.Declined, result)
    }

    @Test
    fun `a numerical logical row should compare real operands without feasibility slack`() {
        val source = prepareNumericalSource(AmplNl.parse(
            logicalModel("o20\no29\nv0\nn0\no24\nv0\nn-1"),
            SemanticOverrides(feasibilityTolerance = SourceTolerance(absolute = ofLong(1))),
        ))
        val negative = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(-0.03125))
        val positive = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.03125))

        assertEquals(LinearSourceCheck.Rejected, source.check(negative, ExecutionControl.Never))
        assertIs<LinearSourceCheck.Accepted>(source.check(positive, ExecutionControl.Never))
    }

    @Test
    fun `a numerical logical row should find a witness for a strict decimal comparison`() {
        val result = solveNumericalSource(logicalModel("o29\nv0\nn0.1", "0 1 2"))

        assertEquals(LinearSourceConclusion.SATISFIABLE, result)
    }

    @Test
    fun `a numerical real comparison should compose with discrete distinctness`() {
        val text = """
            g3 1 1 0
             3 0 0 0 0 2
             0 0
             0 0
             3 0 0
             0 0 0 1
             0 0 0 2 0
             0 0
             0 0
             0 0 0 0 0
            L0
            o29
            v0
            n0.1
            L1
            o74
            2
            v1
            v2
            b
            0 1 2
            0 0 1
            0 0 1
        """.trimIndent()

        val result = solveNumericalSource(text)

        assertEquals(LinearSourceConclusion.SATISFIABLE, result)
    }

    @Test
    fun `a numerical real comparison should compose with bounded complementarity`() {
        val text = """
            g3 1 1 0
             1 1 0 0 0 1
             0 0 1 0 0 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            n0
            L0
            o29
            v0
            n0.1
            r
            5 3 1
            b
            0 1 2
        """.trimIndent()

        val result = solveNumericalSource(text)

        assertEquals(LinearSourceConclusion.SATISFIABLE, result)
    }

    private fun solveNumericalSource(
        text: String,
        operation: ExecutionOperation = ExecutionOperation.SATISFY,
    ): LinearSourceConclusion? {
        val model = AmplNl.parse(text)
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(model, ProblemSettings()), operation, FiniteEngine.BACKTRACK,
        ))
        return SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(100)),
        ).linearSource?.conclusion
    }

    @Test
    fun `a numerical logical row should reject an unsupported analytic domain`() {
        val model = AmplNl.parse(logicalModel("o22\no5\nn-2\nv0\nn0"))
        assertFailsWith<AmplNlFormatException> {
            model.prepare(ProblemSettings())
        }
    }

    private fun logicalModel(body: String, bound: String = "0 -2 2"): String = """
        g3 1 1 0
         1 0 0 0 0 1
         0 0
         0 0
         1 0 0
         0 0 0 1
         0 0 0 0 0
         0 0
         0 0
         0 0 0 0 0
        L0
    """.trimIndent() + "\n$body\nb\n$bound\n"

    @Test
    fun `an exact complementarity row should accept coincident variable bounds`() {
        val text = """
            g3 1 1 0
             1 1 0 0 0
             0 0 1 0 0 0
             0 0
             0 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            n1
            r
            5 3 1
            b
            4 2
        """.trimIndent()

        val model = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))

        assertIs<PolynomialRealProblem>(model.preparedSource())
    }

    @Test
    fun `a numerical complementarity row should qualify the body against its active bound`() {
        val source = prepareNumericalSource(AmplNl.parse(
            """
            g3 1 1 0
             2 1 0 0 0
             0 0 1 0 0 0
             0 0
             0 0 0
             0 0 0 1
             0 0 0 0 0
             1 0
             0 0
             0 0 0 0 0
            C0
            n1
            r
            5 3 1
            b
            0 0 2
            3
            k1
            0
            J0 1
            1 1
            """.trimIndent(),
        ))
        val points = listOf(
            Triple(0.0, 1.0, true), Triple(0.0, -2.0, false),
            Triple(1.0, -1.0, true), Triple(1.0, 1.0, false),
            Triple(2.0, -2.0, true), Triple(2.0, 1.0, false),
        )

        for ((variable, argument, feasible) in points) {
            val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(variable, argument))
            val witness = source.check(point, ExecutionControl.Never)

            if (feasible) assertIs<LinearSourceCheck.Accepted>(witness)
            else assertEquals(LinearSourceCheck.Rejected, witness)
        }
    }

    @Test
    fun `a numerical quotient should accept a negative divisor`() {
        val source = prepareExpression("o3\nn6\nv0", row = "4 -3", bound = "4 -2")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(-2.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical quotient should resolve its nested divisor`() {
        val source = prepareExpression("o3\nn6\no3\nn2\nv0", row = "4 -9", bound = "4 -3")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(-3.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `an evaluated zero product should require its quotient to be defined`() {
        for (divisor in listOf("v0", "n0")) {
            val source = prepareExpression("o2\nn0\no3\nn6\n$divisor", row = "4 0", bound = "4 0")
            val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0))

            assertEquals(LinearSourceCheck.Rejected, source.check(point, ExecutionControl.Never))
        }
    }

    @Test
    fun `a zero divisor should not admit an unsupported sibling domain`() {
        assertFailsWith<AmplNlFormatException> {
            prepareExpression("o0\no3\nn6\nn0\no5\nn-2\nv0", row = "4 0", bound = "4 0")
        }
    }

    @Test
    fun `a numerical inverse hyperbolic cosine should evaluate a variable`() {
        val source = prepareExpression("o52\nv0", row = "4 0.6931471805599453", bound = "4 1.25")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.25))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `an inactive inverse hyperbolic operation should allow an invalid argument`() {
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0))
        for (undefined in listOf("o47\nn1", "o52\nn0.99999999")) {
            val source = prepareExpression("o35\no29\nv0\nn1\n$undefined\nn7", row = "4 7", bound = "4 0")

            assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
        }
    }

    @Test
    fun `a numerical root row should validate nested irrational values`() {
        val source = prepareExpression("o39\no39\nv0", row = "4 1.189207115002721", bound = "4 2")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(2.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical logical row should hold at its decimal boundary`() {
        val comparison = """
            o23
            o2
            n0.1
            v0
            n0.1
        """.trimIndent()
        val source = prepareNumericalSource(AmplNl.parse(logicalModel(comparison)))
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical root row should accept a decimal radicand of zero`() {
        val root = """
            o39
            o1
            o2
            n0.1
            v0
            n0.1
        """.trimIndent()
        val source = prepareExpression(root, "4 0", "0 1 2")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical exponential row should accept its nearest binary64 value`() {
        val source = prepareExpression("o44\nv0", "4 ${exp(16.0)}", "4 16")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(16.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical root row should read a radicand lost to cancellation as zero`() {
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))
        for (subtrahend in listOf("1.4456468917292499e-16", "1.4456468917292502e-16")) {
            val root = """
                o39
                o1
                o1
                o44
                v0
                n2.718281828459045
                n$subtrahend
            """.trimIndent()
            val source = prepareExpression(root, "4 0", "4 1")

            assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never), subtrahend)
        }
    }

    @Test
    fun `a strict numerical comparison should read a difference lost to cancellation as zero`() {
        val difference = "o1\no1\no1\no44\nv0\nn2.718281828459045\nn1.4456468917292499e-16\nn2.2524186180118440e-32"
        val source = prepareNumericalSource(AmplNl.parse(logicalModel("o29\n$difference\nn0", bound = "4 1")))
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))

        assertEquals(LinearSourceCheck.Rejected, source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical root row should accept a radicand whose exponentials cancel`() {
        val source = prepareExpression("o39\no1\no44\nn1\no2\no44\nv0\no44\nv0", "4 0", "4 0.5")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.5))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical root row should decline when its check exhausts the work allowance`() {
        val radicand = "o1\no1\no44\nv0\nn2.718281828459045\nn1.4456468917292499e-16"
        val source = prepareExpression("o39\n$radicand", "4 0", "4 1")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 10 }, WorkMeter { work += it })

        assertEquals(LinearSourceCheck.Declined, source.check(point, stop))
    }

    @Test
    fun `a numerical square root objective should be reported as its binary64 value`() {
        val model = AmplNl.parse(
            """
            g3 1 1 0
             0 0 1 0 0
             0 1
             0 0
             0 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            O0 1
            o39
            n2
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(bigIntOf(1), bigIntOf(8)),
            ), optimalityTolerance = OptimalityTolerance(absolute = ofLong(1))),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(model, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
            maximize = true,
        ))

        val result = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(sqrt(2.0), assertNotNull(outcome.incumbent?.objective).toDouble())
    }

    @Test
    fun `a numerical expression should use the values of its nested extrema`() {
        val source = prepareExpression("o6\no12\n2\nn-5\no15\nv0\no11\n2\nv0\nn3", row = "4 4", bound = "4 -2")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(-2.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical extremum should require an operand quotient to be defined`() {
        val source = prepareExpression("o11\n2\nn0\no3\nn6\nv0", row = "4 0", bound = "4 0")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0))

        assertEquals(LinearSourceCheck.Rejected, source.check(point, ExecutionControl.Never))
    }

    @Test
    fun `a numerical piecewise term should preserve the zero anchor across a negative breakpoint`() {
        val source = prepareExpression("o64\n2\ns1\nn-1\ns3\nv0", row = "4 -4", bound = "4 -2")
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(-2.0))

        assertIs<LinearSourceCheck.Accepted>(source.check(point, ExecutionControl.Never))
    }

    private fun prepareExpression(body: String, row: String, bound: String): PreparedLinearSource {
        val header = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
        """.trimIndent()
        return prepareNumericalSource(AmplNl.parse(listOf(header, "C0", body, "r", row, "b", bound).joinToString("\n")))
    }

    private fun prepareNumericalSource(model: AmplNlModel): PreparedLinearSource {
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(model, ProblemSettings()), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
        return assertNotNull(invocation.linearSource)
    }

    @Test
    fun `a numerical polynomial witness should retain common definitions and both sparse lists`() {
        val model = AmplNl.parse(
            """
            g3 1 1 0
             2 1 1 0 0
             1 1
             0 0
             2 2 2
             0 0 0 1
             0 0 2 0 0
             1 1
             0 0
             0 0 1 0 0
            V2 1 0
            1 1
            o5
            v0
            n2
            C0
            v2
            O0 1
            v2
            r
            4 7
            b
            4 2
            4 1
            k1
            1
            J0 1
            0 1
            G0 1
            0 2
            """.trimIndent(),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(model, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
            maximize = true,
        ))
        val point = Sample(booleanArrayOf(), longArrayOf(2L, 1L))

        val accepted = assertIs<LinearSourceCheck.Accepted>(
            assertNotNull(invocation.linearSource).check(point, ExecutionControl.Never),
        )

        assertEquals(BigFraction.ofLong(9L), accepted.witness.objective)
    }

    @Test
    fun `a constant offset should not widen the relative tolerance of a numerical NL row`() {
        val model = AmplNl.parse(
            """
            g3 1 1 0
             1 2 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 1 0
             1 0
             0 0
             0 0 0 0 0
            C0
            n1000000
            C1
            o5
            v0
            n2
            r
            1 1000000
            1 4
            b
            4 1
            k0
            J0 1
            0 1
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.ZERO, relative = SemanticRational.of(bigIntOf(1), bigIntOf(1000)),
            )),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(model, ProblemSettings()), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
        val point = Sample(booleanArrayOf(), longArrayOf(1L))

        val result = assertNotNull(invocation.linearSource).check(point, ExecutionControl.Never)

        assertEquals(LinearSourceCheck.Rejected, result)
    }

    @Test
    fun `numerical polynomial lifting should observe cancellation`() {
        val model = AmplNl.parse(
            """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o5
            v0
            n2
            r
            1 4
            b
            0 0 3
            """.trimIndent(),
        )
        var polls = 0
        val stop = ExecutionControl(Cancellation { ++polls >= 3 })

        val declined = assertIs<DeferredSourceOutcome.Declined>(model.prepare(ProblemSettings(), stop))
        assertEquals(TerminationReason.Cancelled, declined.reason)
        assertIs<DeferredSourceOutcome.Ready>(model.prepare(ProblemSettings()))
    }

    @Test
    fun `parsing a large constant power should defer evaluation until controlled preparation`() {
        val text = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o0
            v0
            o5
            n2
            n1000000000
            r
            1 0
            b
            0 0 1
        """.trimIndent()

        val numerical = AmplNl.parse(text)
        var work = 0L
        val metered = ExecutionControl(Cancellation { work >= 1000L }, WorkMeter { work += it })
        val cancelled = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(numerical, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
                cancellation = metered,
            ),
        )
        val declined = assertIs<SourceExecutionResult.Declined>(SourceSetup.execute(SourceExecutionRequest(cancelled)))
        assertEquals(TerminationReason.Cancelled, declined.reason)

        val exact = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val exactInvocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(exact, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            ),
        )
        val exactResult = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(
                SourceExecutionRequest(exactInvocation, polynomial = PolynomialTheoryParams(maximumWork = 100L)),
            ),
        )
        assertIs<OpenTheoryResult.Unknown>(exactResult.result.result)
    }

    @Test
    fun `an affine NL model with constant power divisors should remain affine`() {
        val expressions = listOf(
            """
            o3
            n1
            o5
            n2
            n2
            """.trimIndent(),
            """
            o5
            n2
            n-2
            """.trimIndent(),
        )
        for (body in expressions) {
            val text = """
                g3 1 1 0
                 1 1 0 0 0
                 0 0
                 0 0
                 0 0 0
                 0 0 0 1
                 0 0 0 0 0
                 1 0
                 0 0
                 0 0 0 0 0
                C0
                $body
                r
                4 1
                b
                0 0 2
                J0 1
                0 1
            """.trimIndent()
            for (overrides in listOf(
                SemanticOverrides(),
                SemanticOverrides(feasibilityTolerance = SourceTolerance()),
            )) {
                val source = AmplNl.parse(text, overrides).preparedSource() as LinearSourceProblem
                val expected = SemanticRational.of(bigIntOf(3), bigIntOf(4))
                assertEquals(expected, source.rows.single().lower)
                assertEquals(expected, source.rows.single().upper)
            }
        }
    }

    @Test
    fun `a deferred constant power should fold into row offset without inflating relative tolerance`() {
        val text = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o0
            v0
            o5
            n1000
            n2
            r
            1 1000000
            b
            0 0 2
        """.trimIndent()
        val overrides = SemanticOverrides(
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.ZERO,
                relative = SemanticRational.of(bigIntOf(1), bigIntOf(1000)),
            ),
        )
        val model = AmplNl.parse(text, overrides)
        var polls = 0
        val cancelled = assertIs<DeferredSourceOutcome.Declined>(
            model.prepare(ProblemSettings(), ExecutionControl { ++polls >= 2 }),
        )
        assertEquals(TerminationReason.Cancelled, cancelled.reason)

        val prepared = prepareNumericalSource(model)
        val accepted = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0))
        val rejected = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))
        assertIs<LinearSourceCheck.Accepted>(prepared.check(accepted, ExecutionControl.Never))
        assertEquals(LinearSourceCheck.Rejected, prepared.check(rejected, ExecutionControl.Never))
    }

    @Test
    fun `atan2 with piecewise ordinate and deferred positive constant abscissa should prepare cleanly`() {
        val text = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o48
            o64
            2
            n1
            n0
            n2
            v0
            o82
            n2
            r
            4 0
            b
            0 -1 1
        """.trimIndent()
        val exact = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val numerical = AmplNl.parse(text)

        assertIs<DeferredSourceOutcome.Ready>(exact.prepare(ProblemSettings()))
        assertIs<DeferredSourceOutcome.Ready>(numerical.prepare(ProblemSettings()))
    }

    @Test
    fun `exact transcendental NL lowering should observe preparation cancellation`() {
        val text = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o41
            o0
            v0
            o46
            v0
            r
            4 0
            b
            0 -1 1
        """.trimIndent()
        val model = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        var fullWork = 0L
        assertIs<DeferredSourceOutcome.Ready>(
            model.prepare(ProblemSettings(), ExecutionControl(Cancellation.Never, WorkMeter { fullWork += it })),
        )
        assertTrue(fullWork > 1L)
        var spent = 0L
        val limit = fullWork - 1L
        val stop = ExecutionControl(Cancellation { spent >= limit }, WorkMeter { spent += it })
        val declined = assertIs<DeferredSourceOutcome.Declined>(model.prepare(ProblemSettings(), stop))
        assertEquals(TerminationReason.Cancelled, declined.reason)
    }

    @Test
    fun `parsing deeply nested constant squares should preserve power nodes without blowing up`() {
        val squares = "o82\n".repeat(40)
        val text = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o0
            v0
            ${squares}n2
            r
            1 0
            b
            0 0 1
        """.trimIndent()

        val exact = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(exact, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.FIXED,
            ),
        )
        val result = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, polynomial = PolynomialTheoryParams(maximumWork = 100L)),
            ),
        )
        assertIs<OpenTheoryResult.Unknown>(result.result.result)
    }

    @Test
    fun `a power whose fixed integer exponent is itself a power should allow negative bases`() {
        val literalBase = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o0
            v0
            o5
            n-2
            o5
            n2
            n2
            r
            4 16
            b
            0 -1 1
        """.trimIndent()
        val variableBase = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o5
            v0
            o82
            n2
            r
            4 16
            b
            0 -3 -1
        """.trimIndent()
        for (text in listOf(literalBase, variableBase)) {
            val numerical = AmplNl.parse(text)
            assertIs<DeferredSourceOutcome.Ready>(numerical.prepare(ProblemSettings()))
            val exact = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
            val exactInv = SourceSetup.prepare(
                SourceSetupRequest(
                    SourceAttachment(exact, ProblemSettings()), ExecutionOperation.SATISFY, FiniteEngine.FIXED,
                ),
            )
            val exactRes = assertIs<SourceExecutionResult.Polynomial>(
                SourceSetup.execute(SourceExecutionRequest(exactInv)),
            )
            assertIs<OpenTheoryResult.Sat>(exactRes.result.result)
        }
    }

    @Test
    fun `an oversized power inside an exponent should parse and decline during preparation`() {
        fun nlWithExponent(base: Int, exponent: Int): String = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o0
            v0
            o5
            n-2
            o5
            n$base
            n$exponent
            r
            1 0
            b
            0 0 1
        """.trimIndent()
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

        val overflowModel = AmplNl.parse(nlWithExponent(8, 1_000_000_000), exact)
        val overflowDeclined = assertIs<DeferredSourceOutcome.Declined>(overflowModel.prepare(ProblemSettings()))
        assertEquals(TerminationReason.RepresentationDeclined, overflowDeclined.reason)

        val meteredModel = AmplNl.parse(nlWithExponent(3, 1_000_000_000), exact)
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 1000L }, WorkMeter { work += it })
        val meteredDeclined = assertIs<DeferredSourceOutcome.Declined>(meteredModel.prepare(ProblemSettings(), stop))
        assertEquals(TerminationReason.Cancelled, meteredDeclined.reason)
    }

    @Test
    fun `the discrete header should preserve linear variable order`() {
        val model = AmplNl.parse(
            """
            g3 1 1 0
             3 0 0 0 0
             0 0
             0 0
             0 0 0
             0 0 0 1
             1 1 0 0 0
             0 0
             0 0
             0 0 0 0 0
            b
            3
            0 0 1
            2 -7
            """.trimIndent(),
        )

        assertEquals(
            listOf(
                LinearSourceVariable("x0", false),
                LinearSourceVariable("x1", true, ofLong(0), ofLong(1)),
                LinearSourceVariable("x2", true, ofLong(-7)),
            ),
            (model.preparedSource() as LinearSourceProblem).variables,
        )
    }

    @Test
    fun `exact binary input should keep the value encoded in each byte order`() {
        val bodies = listOf(
            "62349a9999999999b93f",
            "62343fb999999999999a",
        )
        for ((index, body) in bodies.withIndex()) {
            val header = """
                ${if (index == 0) 'b' else 'B'}3 1 1 0
                 1 0 0 0 0
                 0 0
                 0 0
                 0 0 0
                 0 0 ${index + 1} 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
            """.trimIndent().encodeToByteArray() + 10.toByte()
            val overrides = SemanticOverrides(feasibilityTolerance = SourceTolerance())
            val bytes = (header + body.hexToByteArray()).iterator()
            val chunks = object : ByteSource {
                override fun next(): ByteArray? = if (bytes.hasNext()) byteArrayOf(bytes.nextByte()) else null

                override fun close() = Unit
            }

            val source = chunks.use { AmplNl.parse(it, overrides) }.preparedSource() as LinearSourceProblem

            val expected = SemanticRational.fromFraction(requireNotNull(BigFraction.ofDouble(0.1)))
            assertEquals(LinearSourceVariable("x0", false, expected, expected), source.variables.single())
        }
    }

    @Test
    fun `compact binary objective records should retain the source objective in either byte order`() {
        val bodies = listOf(
            "43000000007300004f00000000000000006f00006c7011010073ffff72340000000000000040" +
                "6234000000000000f03f3400000000000000404b0100000001000000" +
                "4a000000000100000000000000000000000000004047000000000100000001000000000000000000f83f",
            "43000000007300004f00000000000000006f00006c0001117073ffff72344000000000000000" +
                "62343ff00000000000003440000000000000004b0000000100000001" +
                "4a0000000000000001000000004000000000000000470000000000000001000000013ff8000000000000",
        )
        for ((index, body) in bodies.withIndex()) {
            val header = """
                ${if (index == 0) 'z' else 'Z'}3 1 1 0
                 2 1 1 0 1
                 0 0
                 0 0
                 0 0 0
                 0 0 ${index + 1} 1
                 0 0 0 0 0
                 1 1
                 0 0
                 0 0 0 0 0
            """.trimIndent().encodeToByteArray() + 10.toByte()

            val source = AmplNl.parse(header + body.hexToByteArray()).preparedSource() as LinearSourceProblem

            val objective = assertNotNull(source.objective)
            assertEquals(ofLong(69_999), objective.constant)
            assertEquals(listOf(LinearSourceTerm(1, SemanticRational.of(bigIntOf(3), bigIntOf(2)))), objective.terms)
        }
    }

    @Test
    fun `wide binary Jacobian entries should preserve coefficients with explicit offsets`() {
        val body = "430000000000000000730000723400000000000000406233" +
            "4a00000000000000000100000000000000000000000000000000000000000000000000000000000440"
        val term = LinearSourceTerm(0, SemanticRational.of(bigIntOf(5), bigIntOf(2)))

        val source = AmplNl.parse(singleRowHeader('h', 1).encodeToByteArray() + body.hexToByteArray())
            .preparedSource() as LinearSourceProblem

        assertEquals(listOf(term), source.rows.single().terms)
    }

    @Test
    fun `direct checking should combine nested expressions with either Jacobian layout`() {
        val records = """
            C0
            o54
            2
            o0
            n1
            n2
            o16
            n1
            r
            4 7
            b
            0 0 3
            J0 1
        """.trimIndent() + "\n"
        for (term in listOf("0 2.5", "0 0 2.5")) {
            val text = singleRowHeader('g', 0) + records + term

            val result = AmplNl.checkWitness(text, doubleArrayOf(2.0))

            assertIs<AmplNlWitnessCheck.Accepted>(result)
        }
    }

    @Test
    fun `text Jacobian entries should accept omitted column metadata`() {
        val body = "C0\nn0\nr\n4 2\nb\n3\nJ0 1\n0 2.5\n"

        val source = AmplNl.parse(singleRowHeader('g', 0) + body).preparedSource() as LinearSourceProblem

        assertEquals(listOf(LinearSourceTerm(0, SemanticRational.of(bigIntOf(5), bigIntOf(2)))),
            source.rows.single().terms)
    }

    @Test
    fun `wide binary record indices should reject values outside the declared range`() {
        val error = assertFailsWith<AmplNlFormatException> {
            AmplNl.parse(singleRowHeader('h', 1).encodeToByteArray() + "430000000001000000".hexToByteArray())
        }

        assertTrue("index 4294967296 is outside the declared range" in error.message.orEmpty())
    }

    @Test
    fun `binary suffix records should reject oversized names from the length prefix`() {
        val body = "53000000000000000001000000000000007f000000".hexToByteArray()
        val error = assertFailsWith<AmplNlFormatException> {
            AmplNl.parse(singleRowHeader('h', 1).encodeToByteArray() + body)
        }

        assertTrue("invalid binary NL suffix name length" in error.message.orEmpty())
    }

    private fun singleRowHeader(encoding: Char, arithmetic: Int): String = """
        ${encoding}3 1 1 0
         1 1 0 0 0
         0 0
         0 0
         0 0 0
         0 0 $arithmetic 1
         0 0 0 0 0
         1 0
         0 0
         0 0 0 0 0
    """.trimIndent() + "\n"

    @Test
    fun `character sources should reject binary input explicitly`() {
        val error = assertFailsWith<AmplNlFormatException> { AmplNl.parse("b3 1 1 0\n") }

        assertTrue("binary NL input requires a byte source" in error.message.orEmpty())
    }

    @Test
    fun `numerical solving should ignore common expressions referenced only by free rows`() {
        val source = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 1 0
            V1 0 1
            o43
            v0
            C0
            v1
            r
            3
            b
            4 -1
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(-1.0)))
        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should retain common expressions required by the objective`() {
        val source = """
            g3 1 1 0
             1 1 1 0 0
             1 1
             0 0
             1 1 1
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             1 0 0 0 0
            V1 0 0
            o43
            v0
            C0
            v1
            O0 0
            v1
            r
            3
            b
            4 -1
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(-1.0)))
        assertEquals(
            LinearSourceConclusion.UNSATISFIABLE,
            solveNumericalSource(source, ExecutionOperation.OPTIMIZE),
        )
    }

    @Test
    fun `numerical solving should retain common expressions referenced inside folded active powers`() {
        val source = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 1 0
            V1 0 1
            o43
            v0
            C0
            o5
            v1
            n0
            r
            4 1
            b
            4 -1
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(-1.0)))
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should preserve common dependencies referenced by atan2 signed zero`() {
        val source = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 3 0
            V1 0 1
            n-1
            V2 0 1
            v1
            V3 1 1
            2 0
            n-0.0
            C0
            o48
            v3
            n-1
            r
            1 -3.0
            b
            4 0
        """.trimIndent()

        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should evaluate zero raised to a positive variable exponent`() {
        val source = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o5
            n0
            v0
            r
            4 0
            b
            4 2
        """.trimIndent()

        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should evaluate zero raised to a zero variable exponent`() {
        val source = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o5
            n0
            v0
            r
            4 1
            b
            4 0
        """.trimIndent()

        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should reject zero raised to a negative variable exponent`() {
        val source = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o5
            n0
            v0
            r
            4 0
            b
            4 -1
        """.trimIndent()

        assertEquals(LinearSourceConclusion.UNSATISFIABLE, solveNumericalSource(source))
    }
}
