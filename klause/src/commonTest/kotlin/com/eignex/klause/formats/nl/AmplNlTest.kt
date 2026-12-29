package com.eignex.klause.formats.nl

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SemanticRational.Companion.ofLong
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.semantic
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.DeferredSourceOutcome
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

            val expected = requireNotNull(BigFraction.ofDouble(0.1)).semantic()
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

        assertTrue("4294967296" in error.message.orEmpty(), error.message)
    }

    @Test
    fun `binary suffix records should reject oversized names from the length prefix`() {
        val word = "0000000000000000"
        val body = "430000000000000000730000723400000000000000406233" +
            "4a00000000000000000100000000000000000000000000000000000000000000000000000000000440"
        fun parse(length: String) = AmplNl.parse(
            singleRowHeader('h', 1).encodeToByteArray() + "53${word}0100000000000000$length".hexToByteArray() +
                "priority".encodeToByteArray() + "${word}0100000000000000$body".hexToByteArray(),
        )

        assertFailsWith<AmplNlFormatException> { parse("7f000000") }
        parse("08000000")
    }

    private fun singleRowHeader(encoding: Char, arithmetic: Int): String =
        nlHeaderRows("1 1 0 0 0", nonzeros = "1 0", encoding = encoding, arithmetic = arithmetic)
}
