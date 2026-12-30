package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.executionKind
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
    fun `bounded polling should stop preparation within its work allowance and preserve document reuse`() {
        val document = SmtLib.parse("(declare-const x Real) (assert (= x 1)) (check-sat)")
        val budget = PresolveBudget(1)

        val declined = assertIs<DeferredSourceOutcome.Declined>(
            document.prepare(ProblemSettings(), budget.slice(1).withBoundedPolling()),
        )

        assertEquals(TerminationReason.Cancelled, declined.reason)
        assertTrue(budget.spent() <= 1L)
        val ready = assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings()))
        val problem = assertIs<SmtLibProblem>(ready.metadata)
        assertEquals(mapOf("x" to 0), problem.realVarNames)
    }

    @Test
    fun `exhausted work while arrays are stated should decline and preserve document reuse`() =
        assertDeclinesHalfway(
            "(declare-const a (Array Int Int)) (declare-const i Int) (declare-const j Int) " +
                "(assert (= (select (store a i 1) j) 2)) (assert (= (select a i) 3))",
        )

    @Test
    fun `exhausted work while functions are stated should decline and preserve document reuse`() =
        assertDeclinesHalfway(
            "(declare-sort U 0) (declare-fun f (U) U) (declare-const a U) (declare-const b U) " +
                "(assert (distinct (f a) (f b))) (assert (= (f (f a)) b))",
        )

    @Test
    fun `exhausted work while datatypes are stated should decline and preserve document reuse`() =
        assertDeclinesHalfway(
            "(declare-datatype Nat ((zero) (succ (pred Nat)))) (declare-const m Nat) (declare-const n Nat) " +
                "(assert (distinct m n)) (assert (= (pred m) (pred n)))",
        )

    // Stops the preparation of [script] after half of the work that it needs.
    private fun assertDeclinesHalfway(script: String) {
        val document = SmtLib.parse(script)
        var total = 0L
        val meter = ExecutionControl(accounting = WorkMeter { total += it })
        assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings(), meter))
        var work = 0L
        val stop = ExecutionControl(Cancellation { work > total / 2 }, WorkMeter { work += it })

        val declined = assertIs<DeferredSourceOutcome.Declined>(document.prepare(ProblemSettings(), stop))

        assertEquals(TerminationReason.Cancelled, declined.reason)
        assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings()))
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
    fun `wide bitvector multiplication past the recorded clause limit should route to the lazy session and solve`() {
        val wide = SmtLib.parse(
            "(set-logic QF_BV) " +
                "(declare-const x (_ BitVec 512)) (declare-const y (_ BitVec 512)) " +
                "(assert (= (bvmul x y) (_ bv0 512))) (check-sat)",
        )

        val invocation = prepareSource(SourceAttachment(wide, ProblemSettings()), engine = FiniteEngine.MIXED)
        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertEquals(SourceExecutionKind.SESSION, invocation.executionKind)
        val satisfied = assertIs<SourceAnswer.Satisfied>(result.answer)
        val problem = assertIs<SmtLibProblem>(invocation.deferredMetadata)
        val model = problem.reconstructSessionModel(satisfied.point)
        assertEquals("true", model.evaluate(SExprReader("(= (bvmul x y) (_ bv0 512))").readAll().single()))
        assertEquals(2, problem.reconstructModel(satisfied.point).values.size)
    }

    @Test
    fun `disabling the source session arm should decline a wide bitvector script cleanly`() {
        val wide = SmtLib.parse(
            "(set-logic QF_BV) " +
                "(declare-const x (_ BitVec 512)) (declare-const y (_ BitVec 512)) " +
                "(assert (= (bvmul x y) (_ bv0 512))) (check-sat)",
        )
        val invocation = prepareSource(SourceAttachment(wide, ProblemSettings()), engine = FiniteEngine.MIXED)

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions(ExecutionOption.sourceArm(false))),
        )

        assertEquals(TerminationReason.RepresentationDeclined, assertDeclined(result))
    }

    @Test
    fun `caller supplied objective on wide bitvector session route should decline as unsupported`() {
        val wide = SmtLib.parse(
            "(set-logic QF_BV) " +
                "(declare-const x (_ BitVec 512)) (declare-const y (_ BitVec 512)) " +
                "(assert (= (bvmul x y) (_ bv0 512))) (check-sat)",
        )
        val invocation = prepareSource(
            SourceAttachment(wide, ProblemSettings()),
            operation = ExecutionOperation.OPTIMIZE,
            engine = FiniteEngine.MIXED,
            objective = LinearObjective(constant = 1L),
        )

        assertEquals(TerminationReason.Unsupported, invocation.declineReason)
        val result = SourceSetup.execute(SourceExecutionRequest(invocation))
        assertEquals(TerminationReason.Unsupported, assertDeclined(result))
    }

    @Test
    fun `polymorphic wide bitvector past the recorded clause limit should route to the lazy session and solve`() {
        val wide = SmtLib.parse(
            "(declare-sort-parameter A) " +
                "(declare-const x (_ BitVec 512)) (declare-const y (_ BitVec 512)) " +
                "(assert (= (bvmul x y) (_ bv0 512))) (check-sat)",
        )

        val invocation = prepareSource(SourceAttachment(wide, ProblemSettings()), engine = FiniteEngine.MIXED)
        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertEquals(SourceExecutionKind.SESSION, invocation.executionKind)
        val satisfied = assertIs<SourceAnswer.Satisfied>(result.answer)
        val problem = assertIs<SmtLibProblem>(invocation.deferredMetadata)
        val model = problem.reconstructSessionModel(satisfied.point)
        assertEquals("true", model.evaluate(SExprReader("(= (bvmul x y) (_ bv0 512))").readAll().single()))
    }

    @Test
    fun `zero decision limit on wide bitvector session route should still refute root contradiction`() {
        val wide = SmtLib.parse(
            "(set-logic QF_BV) " +
                "(declare-const x (_ BitVec 512)) (declare-const y (_ BitVec 512)) " +
                "(assert (= (bvmul x y) (_ bv0 512))) (assert false) (check-sat)",
        )
        val invocation = prepareSource(SourceAttachment(wide, ProblemSettings()), engine = FiniteEngine.MIXED)

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions(ExecutionOption.maxDecisions(0L))),
        )

        assertEquals(SourceAnswer.Infeasible, result.answer)
    }

    @Test
    fun `cancellation during polymorphic witness reconstruction should return cancelled cleanly`() {
        val wide = SmtLib.parse(
            "(declare-sort-parameter A) " +
                "(declare-const x (_ BitVec 512)) (declare-const y (_ BitVec 512)) " +
                "(assert (= (bvmul x y) (_ bv0 512))) (check-sat)",
        )
        val invocation = prepareSource(SourceAttachment(wide, ProblemSettings()), engine = FiniteEngine.MIXED)
        var totalPolls = 0
        val counting = ExecutionControl {
            totalPolls++
            false
        }
        assertIs<SourceAnswer.Satisfied>(
            SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(), cancellation = counting)).answer,
        )

        var polls = 0
        val stopAtReconstruction = ExecutionControl { ++polls >= totalPolls }
        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions(), cancellation = stopAtReconstruction),
        )

        assertIs<SourceAnswer.Undecided>(result.answer)
        assertEquals(TerminationReason.Cancelled, result.reason)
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
