package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class SmtLibAdmissionLifecycleTest {
    @Test
    fun `bounded polling should stop preparation at its exact work allowance and preserve document reuse`() {
        val document = SmtLib.parse("(declare-const x Real) (assert (= x 1)) (check-sat)")
        val budget = PresolveBudget(1)

        val declined = assertIs<DeferredSourceOutcome.Declined>(
            document.prepare(ProblemSettings(), budget.slice(1).withBoundedPolling()),
        )

        assertEquals(TerminationReason.Cancelled, declined.reason)
        assertEquals(1L, budget.spent())
        val ready = assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings()))
        val problem = assertIs<SmtLibProblem>(ready.metadata)
        assertEquals(mapOf("x" to 0), problem.realVarNames)
    }

    @Test
    fun `ground array reduction should honor logical poll limit during inner distinct group checks`() {
        val script = buildString {
            appendLine("(set-logic QF_AX)")
            appendLine("(declare-const a (Array Int Int))")
            appendLine("(declare-const d0 Int)")
            appendLine("(declare-const d1 Int)")
            appendLine("(declare-const k0 Int)")
            appendLine("(declare-const k1 Int)")
            repeat(80) {
                appendLine("(assert (distinct k0 d0 d1))")
                appendLine("(assert (distinct k1 d0 d1))")
            }
            var chain = "a"
            for (i in 0 until 40) chain = "(store $chain k0 $i)"
            appendLine("(assert (= (select $chain k1) 0))")
            appendLine("(check-sat)")
        }
        val captured = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        val exposed = exposeSmtGroundFunctions(captured, ExecutionControl.Never)
        var polls = 0
        val stop = ExecutionControl(Cancellation { ++polls >= 5_000 })

        assertFailsWith<PolynomialSourceInterrupted> {
            reduceSmtGroundArrays(exposed, stop)
        }
    }

    @Test
    fun `ground function reduction should honor logical poll limit during inner congruence checks`() {
        val half = 15
        val script = buildString {
            appendLine("(set-logic QF_UF)")
            appendLine("(declare-sort U 0)")
            appendLine("(declare-fun f (U) U)")
            appendLine("(declare-const d U)")
            for (i in 0 until half * 2) {
                appendLine("(declare-const k$i U)")
                appendLine("(declare-const r$i U)")
            }
            val evens = (0 until half * 2 step 2).joinToString(" ") { "k$it" }
            val odds = (1 until half * 2 step 2).joinToString(" ") { "k$it" }
            repeat(60) {
                appendLine("(assert (distinct d $evens))")
                appendLine("(assert (distinct d $odds))")
            }
            for (i in 0 until half * 2) appendLine("(assert (= (f k$i) r$i))")
            appendLine("(check-sat)")
        }
        val captured = captureSmtSource(SExprReader(script).readAll(), ExecutionControl.Never)
        var polls = 0
        val stop = ExecutionControl(Cancellation { ++polls >= 15_000 })

        assertFailsWith<PolynomialSourceInterrupted> {
            reduceSmtGroundFunctions(captured, stop)
        }
    }

    @Test
    fun `a source cancellation should preserve its cause and close the stream without draining`() {
        val cancellation = CancellationException("source stopped")
        var reads = 0
        var closes = 0
        val source = object : CharSource {
            private var closed = false
            override fun close() {
                closed = true
                closes++
            }
            override fun next(): String? {
                if (closed) return null
                if (++reads == 1) return "(declare-const x Real)"
                throw cancellation
            }
        }

        val failure = assertFailsWith<CancellationException> { SmtLib.parse(source) }

        assertSame(cancellation, failure)
        assertEquals(2, reads)
        assertEquals(1, closes)
    }

    @Test
    fun `quadratic objective setup should honor a containing stop after bound probing`() {
        val source = admitSmt(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (<= 1 x 3)) (assert (= y (+ x 1))) (maximize (* y y))",
        )
        var stopped = false
        val request = SourceSetupRequest(source.source, FiniteEngine.BACKTRACK,
            assertNotNull(source.quadraticObjective), source.sense, cancellation = ExecutionControl { stopped })

        val invocation = SourceSetup.prepare(request, onLpStats = { stopped = true })

        assertNull(invocation.preparedPlan)
        val result = assertDeclined(SourceSetup.execute(SourceExecutionRequest(invocation)))
        assertEquals(TerminationReason.Cancelled, result)
    }

    @Test
    fun `linear sources should retain one streaming parse`() {
        var opens = 0

        val document = SmtLib.parse({
            opens++
            StringCharSource("(declare-const x Real) (assert (< x 1)) (check-sat)")
        })

        assertIs<Problem>(document.admit().source.originalSource)
        assertEquals(1, opens)
    }

    @Test
    fun `unused real helpers should retain one linear streaming parse`() {
        for (definition in listOf(
            "(define-fun f ((x Real)) Real (+ x 1))",
            "(define-fun f ((x Real)) Real (* x x))",
            "(define-fun f () Real 3)",
        )) {
            var opens = 0

            val document = SmtLib.parse({
                opens++
                StringCharSource("$definition (declare-const x Real) (assert (= (* (+ 1 1) x) 6)) (check-sat)")
            })

            assertEquals(mapOf("x" to 0), document.admit().realVarNames)
            assertEquals(1, opens)
        }
    }

    @Test
    fun `polynomial admission should open and close its source once`() {
        val text = "(declare-const x Real) (assert (= (* x x) 2)) (check-sat)"
        var opens = 0
        var closes = 0

        val document = SmtLib.parse({
            opens++
            check(opens == 1)
            closingSource(text) { closes++ }
        })

        assertEquals(mapOf("x" to 0), document.admit().realVarNames)
        assertEquals(1, opens)
        assertEquals(1, closes)
    }

    @Test
    fun `polynomial admission should exhaust its in memory source once`() {
        var opens = 0
        var exhausted = false

        val document = SmtLib.parse({
            opens++
            check(opens == 1)
            val chunks = ArrayDeque(
                listOf("(declare-const x Real) (assert (= (* x x) 2))", "(check-sat)"),
            )
            object : CharSource {
                override fun close() = chunks.clear()
                override fun next(): String? = chunks.removeFirstOrNull().also {
                    if (it == null) exhausted = true
                }
            }
        })

        assertEquals(mapOf("x" to 0), document.admit().realVarNames)
        assertEquals(1, opens)
        assertTrue(exhausted)
    }

    @Test
    fun `polynomial admission should retain the original commands when a factory cannot replay them`() {
        var opens = 0

        val document = SmtLib.parse({
            opens++
            StringCharSource(if (opens == 1) {
                "(declare-const x Real) (assert (= (* x x) 2)) (check-sat)"
            } else "(assert false) (check-sat)")
        })

        assertEquals(mapOf("x" to 0), document.admit().realVarNames)
        assertEquals(mapOf("x" to 0), document.admit().realVarNames)
        assertEquals(1, opens)
    }

    @Test
    fun `malformed source syntax should close once without retrying`() {
        var opens = 0
        var closes = 0

        assertFailsWith<UnsupportedSmtException> {
            SmtLib.parse({
                opens++
                check(opens == 1)
                closingSource(")") { closes++ }
            })
        }
        assertEquals(1, opens)
        assertEquals(1, closes)
    }

    @Test
    fun `work exhaustion during deferred preparation should decline without reopening the stream`() {
        var opens = 0
        var closes = 0
        val document = SmtLib.parse({
            opens++
            closingSource("(declare-const x Real) (assert (= (exp x) 1)) (check-sat)") { closes++ }
        })
        assertEquals(1, opens)
        assertEquals(1, closes)

        var work = 0L
        val control = ExecutionControl(Cancellation { work > 0L }, WorkMeter { work += it })
        val declined = assertIs<DeferredSourceOutcome.Declined>(document.prepare(ProblemSettings(), control))

        assertEquals(TerminationReason.Cancelled, declined.reason)
        assertEquals(1, opens)
        assertTrue(work > 0L)
        assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings()))
    }

    @Test
    fun `wide bitvectors should parse without lowering and decline cleanly under preparation control`() {
        val million = SmtLib.parse("(declare-const x (_ BitVec 1000000)) (assert (= x x)) (check-sat)")
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 1000L }, WorkMeter { work += it })
        val cancelled = assertIs<DeferredSourceOutcome.Declined>(million.prepare(ProblemSettings(), stop))
        assertEquals(TerminationReason.Cancelled, cancelled.reason)

        val unrepresentable = SmtLib.parse("(declare-const x (_ BitVec 10000000000)) (assert (= x x)) (check-sat)")
        val declined = assertIs<DeferredSourceOutcome.Declined>(unrepresentable.prepare(ProblemSettings()))
        assertEquals(TerminationReason.RepresentationDeclined, declined.reason)
    }

    @Test
    fun `interrupted bitvector circuit lowering should leave the parsed document reusable`() {
        val document = SmtLib.parse(
            "(declare-const x (_ BitVec 16)) (declare-const y (_ BitVec 16)) " +
                "(assert (= (bvmul x y) (_ bv6 16))) (check-sat)",
        )
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 50L }, WorkMeter { work += it })

        val declined = assertIs<DeferredSourceOutcome.Declined>(document.prepare(ProblemSettings(), stop))
        assertEquals(TerminationReason.Cancelled, declined.reason)

        val ready = assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings()))
        val problem = assertIs<SmtLibProblem>(ready.metadata)
        assertIs<OpenTheoryResult.Sat>(problem.solveSource())
    }

    @Test
    fun `bound cancellation during factor lowering should stop bound inference without failing preparation`() {
        val document = SmtLib.parse(
            "(declare-const x Int) (assert (>= x 0)) (assert (<= x 10)) (assert (= x 5)) (check-sat)",
        )

        val ready = assertIs<DeferredSourceOutcome.Ready>(
            document.prepare(
                ProblemSettings(),
                cancellation = ExecutionControl.Never,
                boundCancellation = ExecutionControl { true },
            ),
        )
        val problem = assertIs<SmtLibProblem>(ready.metadata)
        assertTrue(problem.model.intBounds.isOpenLower(problem.intVarNames.getValue("x")))
        assertTrue(problem.model.intBounds.isOpenUpper(problem.intVarNames.getValue("x")))

        val invocation = prepareSource(SourceAttachment(document, ProblemSettings()))
        assertIs<SourceProblemRoute.Finite>(invocation.route)
        val sat = assertIs<OpenTheoryResult.Sat>(problem.solveSource())
        assertEquals("5", sat.assignment.intValue(problem.intVarNames.getValue("x")))
    }

    @Test
    fun `interrupted arithmetic reduction should decline cleanly and preserve document reuse`() {
        val document = SmtLib.parse(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (= (* x y) 6)) (assert (= (div x y) 1)) (check-sat)",
        )
        var fullWork = 0L
        assertIs<DeferredSourceOutcome.Ready>(
            document.prepare(ProblemSettings(), ExecutionControl(Cancellation.Never, WorkMeter { fullWork += it })),
        )
        assertTrue(fullWork > 10L)

        var spent = 0L
        val limit = fullWork - 1L
        val stop = ExecutionControl(Cancellation { spent >= limit }, WorkMeter { spent += it })
        val declined = assertIs<DeferredSourceOutcome.Declined>(document.prepare(ProblemSettings(), stop))
        assertEquals(TerminationReason.Cancelled, declined.reason)
        assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings()))
    }

    @Test
    fun `attached native source preparation should report timeout when a logical deadline expires`() {
        val clock = TestTimeSource()
        val deadline = clock.markNow() + 1.seconds
        clock += 2.seconds
        val source = NonlinearIntegerProblem(
            formula = PolynomialRealFormula.Constant(true),
            numericCount = 2,
            boolCount = 0,
            intVarNames = mapOf("x" to 0, "y" to 1),
            realVarNames = emptyMap(),
            boolVarNames = emptyMap(),
        )
        val request = SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.SATISFY,
            FiniteEngine.BACKTRACK,
            cancellation = ExecutionControl.until(deadline),
        )

        val invocation = SourceSetup.prepare(request)

        assertEquals(TerminationReason.Timeout, invocation.declineReason)
    }

    @Test
    fun `factor lowering should observe cancellation during declaration ingestion`() {
        val declarations = (0 until 64).joinToString(" ") { "(declare-const b$it Bool)" }
        val document = SmtLib.parse("$declarations (check-sat)")
        var fullWork = 0L
        assertIs<DeferredSourceOutcome.Ready>(
            document.prepare(ProblemSettings(), ExecutionControl(Cancellation.Never, WorkMeter { fullWork += it })),
        )

        var spent = 0L
        val limit = fullWork - 10L
        val stop = ExecutionControl(Cancellation { spent >= limit }, WorkMeter { spent += it })
        val declined = assertIs<DeferredSourceOutcome.Declined>(document.prepare(ProblemSettings(), stop))

        assertEquals(TerminationReason.Cancelled, declined.reason)
        assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings()))
    }

    private fun closingSource(text: String, onClose: () -> Unit): CharSource {
        val source = StringCharSource(text)
        return object : CharSource {
            override fun next(): String? = source.next()
            override fun close() = onClose()
        }
    }
}
