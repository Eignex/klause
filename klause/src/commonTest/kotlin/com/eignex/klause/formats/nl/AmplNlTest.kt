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
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.prepareSource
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

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0))
        assertEquals(LinearSourceCheck.Rejected, source.checkAt(1.00000001))
    }

    @Test
    fun `a numerical numberof should preserve repeated operands`() {
        val source = prepareExpression("o60\n3\nn1\nv0\nv0", "4 2", "0 0 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0))
    }

    @Test
    fun `a numerical numberof objective should retain its source optimum`() {
        val header = nlHeaderRows("1 0 1 0 0", nonlinear = "0 1", nonlinearVariables = "0 1 0")
        val body = "o60\n2\nn1\nv0\nb\n0 0 2"

        for ((sense, value) in listOf(0 to 0L, 1 to 1L)) {
            val model = AmplNl.parse("${header}O0 $sense\n$body")
            val invocation = prepareSource(
                SourceAttachment(model, ProblemSettings()), ExecutionOperation.OPTIMIZE, maximize = sense == 1,
            )

            val result = assertNotNull(SourceSetup.execute(SourceExecutionRequest(invocation)).linearSource)

            assertEquals(LinearSourceConclusion.OPTIMAL, result.conclusion)
            assertEquals(BigFraction.ofLong(value), result.incumbent?.objective)
        }
    }

    @Test
    fun `a numerical conditional should use only the selected branch value`() {
        val source = prepareExpression("o35\no29\nv0\nn0\nn7\nn11", "4 11", "0 -2 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(-1.0))
        assertEquals(LinearSourceCheck.Rejected, source.checkAt(1.0))
    }

    @Test
    fun `a numerical conditional should permit a zero divisor in an inactive nested branch`() {
        val source = prepareExpression("o35\no29\nv0\nn0\no35\no28\nv0\nn0\no3\nn6\nv0\nn5\nn7", "4 7", "0 -2 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(0.0))
    }

    @Test
    fun `a numerical conditional should reject a zero divisor in the selected branch`() {
        val source = prepareExpression("o35\no28\nv0\nn0\no3\nn0\nv0\nn0", "4 0", "0 -2 2")

        assertEquals(LinearSourceCheck.Rejected, source.checkAt(0.0))
    }

    @Test
    fun `a numerical disjunction should skip an undefined quotient after a true quotient comparison`() {
        val first = "o24\nv0\nn0"
        val second = "o24\no3\nn6\nv0\nn3"
        val last = "o29\no3\nn1\no1\nv0\nn2\nn0"
        val source = prepareNumericalSource(AmplNl.parse(logicalModel("o71\n3\n$first\n$second\n$last")))

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(2.0))
    }

    @Test
    fun `a numerical conditional should stop when condition checking is cancelled`() {
        val source = prepareExpression("o35\no29\nv0\nn0\nn7\nn11", "4 11", "0 -2 2")
        var polls = 0

        val result = source.checkAt(1.0, stop = ExecutionControl { ++polls >= 3 })

        assertEquals(LinearSourceCheck.Declined, result)
    }

    @Test
    fun `a numerical logical row should compare real operands without feasibility slack`() {
        val source = prepareNumericalSource(AmplNl.parse(
            logicalModel("o20\no29\nv0\nn0\no24\nv0\nn-1"),
            SemanticOverrides(feasibilityTolerance = SourceTolerance(absolute = ofLong(1))),
        ))

        assertEquals(LinearSourceCheck.Rejected, source.checkAt(-0.03125))
        assertIs<LinearSourceCheck.Accepted>(source.checkAt(0.03125))
    }

    @Test
    fun `a numerical logical row should find a witness for a strict decimal comparison`() {
        val result = solveNumericalSource(logicalModel("o29\nv0\nn0.1", "0 1 2"))

        assertEquals(LinearSourceConclusion.SATISFIABLE, result)
    }

    @Test
    fun `a numerical real comparison should compose with discrete distinctness`() {
        val text = nlHeaderRows("3 0 0 0 0 2", nonlinearVariables = "3 0 0", discrete = "0 0 0 2 0") + """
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
        val text = nlHeaderRows("1 1 0 0 0 1", nonlinear = "0 0 1 0 0 0", nonlinearVariables = "1 0 0") + """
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
        val invocation = prepareSource(SourceAttachment(model, ProblemSettings()), operation)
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

    private fun logicalModel(body: String, bound: String = "0 -2 2"): String =
        nlHeaderRows("1 0 0 0 0 1", nonlinearVariables = "1 0 0") +
            listOf("L0", body, "b", bound, "").joinToString("\n")

    @Test
    fun `an exact complementarity row should accept coincident variable bounds`() {
        val text = nlHeaderRows("1 1 0 0 0", nonlinear = "0 0 1 0 0 0") + """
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
            nlHeaderRows("2 1 0 0 0", nonlinear = "0 0 1 0 0 0", nonzeros = "1 0") + """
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
            val witness = source.checkAt(variable, argument)

            if (feasible) assertIs<LinearSourceCheck.Accepted>(witness)
            else assertEquals(LinearSourceCheck.Rejected, witness)
        }
    }

    @Test
    fun `a numerical quotient should accept a negative divisor`() {
        val source = prepareExpression("o3\nn6\nv0", row = "4 -3", bound = "4 -2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(-2.0))
    }

    @Test
    fun `a numerical quotient should resolve its nested divisor`() {
        val source = prepareExpression("o3\nn6\no3\nn2\nv0", row = "4 -9", bound = "4 -3")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(-3.0))
    }

    @Test
    fun `an evaluated zero product should require its quotient to be defined`() {
        for (divisor in listOf("v0", "n0")) {
            val source = prepareExpression("o2\nn0\no3\nn6\n$divisor", row = "4 0", bound = "4 0")

            assertEquals(LinearSourceCheck.Rejected, source.checkAt(0.0))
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

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.25))
    }

    @Test
    fun `an inactive inverse hyperbolic operation should allow an invalid argument`() {
        for (undefined in listOf("o47\nn1", "o52\nn0.99999999")) {
            val source = prepareExpression("o35\no29\nv0\nn1\n$undefined\nn7", row = "4 7", bound = "4 0")

            assertIs<LinearSourceCheck.Accepted>(source.checkAt(0.0))
        }
    }

    @Test
    fun `a numerical root row should validate nested irrational values`() {
        val source = prepareExpression("o39\no39\nv0", row = "4 1.189207115002721", bound = "4 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(2.0))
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

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0))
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

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0))
    }

    @Test
    fun `a numerical exponential row should accept its nearest binary64 value`() {
        val source = prepareExpression("o44\nv0", "4 ${exp(16.0)}", "4 16")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(16.0))
    }

    @Test
    fun `a numerical root row should read a radicand lost to cancellation as zero`() {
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

            assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0), subtrahend)
        }
    }

    @Test
    fun `a strict numerical comparison should read a difference lost to cancellation as zero`() {
        val difference = "o1\no1\no1\no44\nv0\nn2.718281828459045\nn1.4456468917292499e-16\nn2.2524186180118440e-32"
        val source = prepareNumericalSource(AmplNl.parse(logicalModel("o29\n$difference\nn0", bound = "4 1")))

        assertEquals(LinearSourceCheck.Rejected, source.checkAt(1.0))
    }

    @Test
    fun `a numerical root row should accept a radicand whose exponentials cancel`() {
        val source = prepareExpression("o39\no1\no44\nn1\no2\no44\nv0\no44\nv0", "4 0", "4 0.5")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(0.5))
    }

    @Test
    fun `a numerical root row should decline when its check exhausts the work allowance`() {
        val radicand = "o1\no1\no44\nv0\nn2.718281828459045\nn1.4456468917292499e-16"
        val source = prepareExpression("o39\n$radicand", "4 0", "4 1")
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 10 }, WorkMeter { work += it })

        assertEquals(LinearSourceCheck.Declined, source.checkAt(1.0, stop = stop))
    }

    @Test
    fun `a numerical square root objective should be reported as its binary64 value`() {
        val model = AmplNl.parse(
            nlHeaderRows("0 0 1 0 0", nonlinear = "0 1") + """
            O0 1
            o39
            n2
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(bigIntOf(1), bigIntOf(8)),
            ), optimalityTolerance = OptimalityTolerance(absolute = ofLong(1))),
        )
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()), ExecutionOperation.OPTIMIZE, maximize = true,
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertLinear(result)
        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(sqrt(2.0), assertNotNull(outcome.incumbent?.objective).toDouble())
    }

    @Test
    fun `a numerical expression should use the values of its nested extrema`() {
        val source = prepareExpression("o6\no12\n2\nn-5\no15\nv0\no11\n2\nv0\nn3", row = "4 4", bound = "4 -2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(-2.0))
    }

    @Test
    fun `a numerical extremum should require an operand quotient to be defined`() {
        val source = prepareExpression("o11\n2\nn0\no3\nn6\nv0", row = "4 0", bound = "4 0")

        assertEquals(LinearSourceCheck.Rejected, source.checkAt(0.0))
    }

    @Test
    fun `a numerical piecewise term should preserve the zero anchor across a negative breakpoint`() {
        val source = prepareExpression("o64\n2\ns1\nn-1\ns3\nv0", row = "4 -4", bound = "4 -2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(-2.0))
    }

    private fun prepareExpression(body: String, row: String, bound: String): PreparedLinearSource =
        prepareNumericalSource(AmplNl.parse(singleRowModel(body, row, bound)))

    private fun PreparedLinearSource.checkAt(
        vararg reals: Double,
        stop: ExecutionControl = ExecutionControl.Never,
    ): LinearSourceCheck = check(Sample(booleanArrayOf(), longArrayOf(), reals), stop)

    private fun prepareNumericalSource(model: AmplNlModel): PreparedLinearSource {
        val invocation = prepareSource(SourceAttachment(model, ProblemSettings()))
        return assertNotNull(invocation.linearSource)
    }

    @Test
    fun `a numerical polynomial witness should retain common definitions and both sparse lists`() {
        val model = AmplNl.parse(
            nlHeaderRows(
                "2 1 1 0 0", nonlinear = "1 1", nonlinearVariables = "2 2 2", discrete = "0 0 2 0 0",
                nonzeros = "1 1", commonExpressions = "0 0 1 0 0",
            ) + """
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
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()), ExecutionOperation.OPTIMIZE, maximize = true,
        )
        val point = Sample(booleanArrayOf(), longArrayOf(2L, 1L))

        val accepted = assertIs<LinearSourceCheck.Accepted>(
            assertNotNull(invocation.linearSource).check(point, ExecutionControl.Never),
        )

        assertEquals(BigFraction.ofLong(9L), accepted.witness.objective)
    }

    @Test
    fun `a constant offset should not widen the relative tolerance of a numerical NL row`() {
        val model = AmplNl.parse(
            nlHeaderRows(
                "1 2 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", discrete = "0 0 0 1 0", nonzeros = "1 0",
            ) + """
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
        val invocation = prepareSource(SourceAttachment(model, ProblemSettings()))
        val point = Sample(booleanArrayOf(), longArrayOf(1L))

        val result = assertNotNull(invocation.linearSource).check(point, ExecutionControl.Never)

        assertEquals(LinearSourceCheck.Rejected, result)
    }

    @Test
    fun `numerical polynomial lifting should observe cancellation`() {
        val model = AmplNl.parse(singleRowModel("o5 v0 n2", "1 4", "0 0 3"))
        var polls = 0
        val stop = ExecutionControl(Cancellation { ++polls >= 3 })

        val declined = assertIs<DeferredSourceOutcome.Declined>(model.prepare(ProblemSettings(), stop))
        assertEquals(TerminationReason.Cancelled, declined.reason)
        assertIs<DeferredSourceOutcome.Ready>(model.prepare(ProblemSettings()))
    }

    @Test
    fun `parsing a large constant power should defer evaluation until controlled preparation`() {
        val text = singleRowModel("o0 v0 o5 n2 n1000000000", "1 0", "0 0 1")

        val numerical = AmplNl.parse(text)
        var work = 0L
        val metered = ExecutionControl(Cancellation { work >= 1000L }, WorkMeter { work += it })
        val cancelled = prepareSource(
            SourceAttachment(numerical, ProblemSettings()), engine = FiniteEngine.FIXED, cancellation = metered,
        )
        val declined = assertDeclined(SourceSetup.execute(SourceExecutionRequest(cancelled)))
        assertEquals(TerminationReason.Cancelled, declined)

        val exact = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val exactInvocation = prepareSource(SourceAttachment(exact, ProblemSettings()), engine = FiniteEngine.FIXED)
        val exactResult = assertPolynomial(
            SourceSetup.execute(
                SourceExecutionRequest(exactInvocation, polynomial = PolynomialTheoryParams(maximumWork = 100L)),
            ),
        )
        assertIs<OpenTheoryResult.Unknown>(exactResult)
    }

    @Test
    fun `an affine NL model with constant power divisors should remain affine`() {
        for (body in listOf("o3 n1 o5 n2 n2", "o5 n2 n-2")) {
            val text = singleRowHeader('g', 0) +
                listOf("C0", body.replace(' ', '\n'), "r", "4 1", "b", "0 0 2", "J0 1", "0 1").joinToString("\n")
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
        val text = singleRowModel("o0 v0 o5 n1000 n2", "1 1000000", "0 0 2")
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
        assertIs<LinearSourceCheck.Accepted>(prepared.checkAt(0.0))
        assertEquals(LinearSourceCheck.Rejected, prepared.checkAt(1.0))
    }

    @Test
    fun `atan2 with piecewise ordinate and deferred positive constant abscissa should prepare cleanly`() {
        val text = singleRowModel("o48 o64 2 n1 n0 n2 v0 o82 n2", "4 0", "0 -1 1")
        val exact = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val numerical = AmplNl.parse(text)

        assertIs<DeferredSourceOutcome.Ready>(exact.prepare(ProblemSettings()))
        assertIs<DeferredSourceOutcome.Ready>(numerical.prepare(ProblemSettings()))
    }

    @Test
    fun `exact transcendental NL lowering should observe preparation cancellation`() {
        val text = singleRowModel("o41 o0 v0 o46 v0", "4 0", "0 -1 1")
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
        val squares = "o82 ".repeat(40)
        val text = singleRowModel("o0 v0 ${squares}n2", "1 0", "0 0 1")

        val exact = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val invocation = prepareSource(SourceAttachment(exact, ProblemSettings()), engine = FiniteEngine.FIXED)
        val result = assertPolynomial(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, polynomial = PolynomialTheoryParams(maximumWork = 100L)),
            ),
        )
        assertIs<OpenTheoryResult.Unknown>(result)
    }

    @Test
    fun `a power whose fixed integer exponent is itself a power should allow negative bases`() {
        val literalBase = singleRowModel("o0 v0 o5 n-2 o5 n2 n2", "4 16", "0 -1 1")
        val variableBase = singleRowModel("o5 v0 o82 n2", "4 16", "0 -3 -1")
        for (text in listOf(literalBase, variableBase)) {
            val numerical = AmplNl.parse(text)
            assertIs<DeferredSourceOutcome.Ready>(numerical.prepare(ProblemSettings()))
            val exact = AmplNl.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))
            val exactInv = prepareSource(SourceAttachment(exact, ProblemSettings()), engine = FiniteEngine.FIXED)
            val exactRes = assertPolynomial(
                SourceSetup.execute(SourceExecutionRequest(exactInv)),
            )
            assertIs<OpenTheoryResult.Sat>(exactRes)
        }
    }

    @Test
    fun `an oversized power inside an exponent should parse and decline during preparation`() {
        fun nlWithExponent(base: Int, exponent: Int): String =
            singleRowModel("o0 v0 o5 n-2 o5 n$base n$exponent", "1 0", "0 0 1")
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
    fun `parsing exact decimals with large scales should defer expansion until controlled preparation`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val largeModel = AmplNl.parse(singleRowModel("o2 n1e-100001 v0", "4 1e-100001", "0 0 2"), exact)
        assertIs<DeferredSourceOutcome.Ready>(largeModel.prepare(ProblemSettings()))

        val hugeModel = AmplNl.parse(singleRowModel("o2 n1e-5000000 v0", "4 1e-5000000", "0 0 2"), exact)
        var work = 0L
        val tight = ExecutionControl(Cancellation { work >= 1_000L }, WorkMeter { work += it })
        val declined = assertIs<DeferredSourceOutcome.Declined>(hugeModel.prepare(ProblemSettings(), tight))
        assertEquals(TerminationReason.Cancelled, declined.reason)
    }

    @Test
    fun `the discrete header should preserve linear variable order`() {
        val model = AmplNl.parse(
            nlHeaderRows("3 0 0 0 0", discrete = "1 1 0 0 0") + """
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
            val header = nlHeaderRows(
                "1 0 0 0 0", encoding = if (index == 0) 'b' else 'B', arithmetic = index + 1,
            ).encodeToByteArray()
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
            val header = nlHeaderRows(
                "2 1 1 0 1", nonzeros = "1 1", encoding = if (index == 0) 'z' else 'Z', arithmetic = index + 1,
            ).encodeToByteArray()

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

    private fun singleRowHeader(encoding: Char, arithmetic: Int): String =
        nlHeaderRows("1 1 0 0 0", nonzeros = "1 0", encoding = encoding, arithmetic = arithmetic)

    @Test
    fun `character sources should reject binary input explicitly`() {
        val error = assertFailsWith<AmplNlFormatException> { AmplNl.parse("b3 1 1 0\n") }

        assertTrue("binary NL input requires a byte source" in error.message.orEmpty())
    }

    @Test
    fun `numerical solving should ignore common expressions referenced only by free rows`() {
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 1 0",
        ) + """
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
        val source = nlHeaderRows(
            "1 1 1 0 0", nonlinear = "1 1", nonlinearVariables = "1 1 1", commonExpressions = "1 0 0 0 0",
        ) + """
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
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 1 0",
        ) + """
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
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 3 0",
        ) + """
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
        val source = singleRowModel("o5 n0 v0", "4 0", "4 2")

        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should evaluate zero raised to a zero variable exponent`() {
        val source = singleRowModel("o5 n0 v0", "4 1", "4 0")

        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should reject zero raised to a negative variable exponent`() {
        val source = singleRowModel("o5 n0 v0", "4 0", "4 -1")

        assertEquals(LinearSourceConclusion.UNSATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving and direct checking should ignore common expression domains in untaken branches`() {
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 1 0",
        ) + """
            V1 0 1
            o3
            n1
            v0
            C0
            o35
            o24
            v0
            n0
            n7
            v1
            r
            4 7
            b
            4 0
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(0.0)))
        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving and direct checking should reject common expression domains in taken branches`() {
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 1 0",
        ) + """
            V1 0 1
            o3
            n1
            v0
            C0
            o35
            o24
            v0
            n0
            v1
            n7
            r
            4 7
            b
            4 0
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(0.0)))
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving and direct checking should guard chained conditional common expressions`() {
        val source = nlHeaderRows(
            "2 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "2 0 0", commonExpressions = "0 0 0 2 0",
        ) + """
            V2 0 1
            o3
            n1
            v0
            V3 0 1
            o35
            o29
            v1
            n0
            v2
            n-1
            C0
            o35
            o29
            v3
            n0
            v2
            n0
            r
            4 0
            b
            4 0
            4 -1
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(0.0, -1.0)))
        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should mask inactive total unary functions inside conditional commons`() {
        val source = nlHeaderRows(
            "1 1 0 0 0", nonlinear = "1 0", nonlinearVariables = "1 0 0", commonExpressions = "0 0 0 1 0",
        ) + """
            V1 0 1
            o35
            o22
            v0
            n0
            o44
            v0
            n0
            C0
            o35
            o29
            v0
            n0
            v1
            n0
            r
            4 0
            b
            4 1000
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(1000.0)))
        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving should preserve negative zero through sum lists before atan2`() {
        val source = singleRowModel("o48 o54 3 n-0.0 n-0.0 n-0.0 n-1", "1 0", "4 0")

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(0.0)))
        assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving and direct checking should treat empty sum lists as positive zero before atan2`() {
        val source = singleRowModel("o48 o54 0 n-1", "1 0", "4 0")

        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(0.0)))
        assertEquals(LinearSourceConclusion.UNSATISFIABLE, solveNumericalSource(source))
    }

    @Test
    fun `numerical solving and direct checking should preserve negative zero through asinh and atanh before atan2`() {
        for (opcode in listOf(50, 47)) {
            val source = singleRowModel("o48 o$opcode n-0.0 n-1", "1 0", "4 0")

            assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(0.0)), "o$opcode")
            assertEquals(LinearSourceConclusion.SATISFIABLE, solveNumericalSource(source), "o$opcode")
        }
    }
}
