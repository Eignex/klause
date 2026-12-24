package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.realProblem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.open.toExactString
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import org.junit.BeforeClass
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class TranscendentalOptimizationTest {
    companion object {
        @BeforeClass
        @JvmStatic
        fun initializeRuntime() {
            val params = TranscendentalTheoryParams(maximumWork = 2500)
            OpenTheoryPipeline.optimize(objectiveSource().pipelineRequest(), params)
            SourceSetup.execute(SourceExecutionRequest(finiteInvocation(), params))
        }

        private fun objectiveSource(declarations: String = "") = assertIs<TranscendentalProblem>(admitSmt(
            "$declarations (declare-const x Real) (assert (>= (exp x) 2)) (minimize x) (check-sat)",
        ).source.originalSource)

        private fun finiteInvocation(): PreparedSourceInvocation {
            val factors = realProblem(
                AllDifferent(intArrayOf(0, 1), 0, 2),
                intDomains = arrayOf(IntDomain(0, 0), IntDomain(0, 1)),
            )
            val source = objectiveSource("(declare-const i Int) (declare-const j Int)").withFactors(factors)
            return prepareSource(SourceAttachment(source, factors.settings), ExecutionOperation.OPTIMIZE)
        }
    }

    @Test
    fun `standalone optimization preserves checked improvements after cancellation`() {
        val source = objectiveSource()
        val accepted = ArrayList<BigFraction>()
        val params = TranscendentalTheoryParams(cancellation = ExecutionControl { accepted.size == 2 })

        val execution = OpenTheoryPipeline.optimize(source.pipelineRequest(), params) {
            accepted += expWitnessValue(it)
        }

        val result = assertIs<OpenTheoryOptimum.Bounded>(execution.result.result)
        assertEquals(2, accepted.size)
        assertTrue(accepted[1] < accepted[0])
        assertEquals(accepted[1], result.value)
        assertEquals(TerminationReason.Cancelled, result.reason)
    }

    @Test
    fun `finite composition accepts only points satisfying the native factors and the cutoff`() {
        val accepted = ArrayList<BigFraction>()
        val params = TranscendentalTheoryParams(cancellation = ExecutionControl { accepted.size == 2 })
        val invocation = finiteInvocation()

        val execution = assertIs<SourceExecutionResult.TranscendentalOptimization>(SourceSetup.execute(
            SourceExecutionRequest(invocation, params), SourceExecutionCallbacks(onLinearIncumbent = {
                assertEquals(0L, it.sample.intValue(0))
                assertEquals(1L, it.sample.intValue(1))
                accepted += expWitnessValue(it)
            }),
        ))

        assertEquals(2, accepted.size)
        assertTrue(accepted[1] < accepted[0])
        assertEquals(accepted[1], assertIs<OpenTheoryOptimum.Bounded>(execution.result.result.result).value)
    }

    @Test
    fun `a native work cap spans feasibility and strict improvement`() {
        val source = objectiveSource()
        val cap = 2500L
        var charged = 0L
        val meter = ExecutionControl(accounting = WorkMeter { charged += it })
        val params = TranscendentalTheoryParams(maximumWork = cap, cancellation = meter)

        val execution = OpenTheoryPipeline.optimize(source.pipelineRequest(), params)

        val result = assertIs<OpenTheoryOptimum.Bounded>(execution.result.result)
        assertEquals(TerminationReason.BudgetExhausted, result.reason)
        assertTrue(execution.workSpent in 1..cap)
        assertEquals(execution.workSpent, charged)
        assertEquals(assertIs<SourceValue.Rational>(execution.result.acceptedIncumbent?.value).value, result.value)
    }

    @Test
    fun `a paused descent keeps its incumbent and charges read by the next cutoff`() {
        val source = objectiveSource()
        var publications = 0
        val params = TranscendentalTheoryParams(cancellation = ExecutionControl { publications == 2 })
        val publication = SourcePublicationObserver { publications++ }
        TranscendentalWorkerAdapter(source, params, FiniteEngine.BACKTRACK).use { worker ->
            TranscendentalDescent(worker, params, requireNotNull(source.objective), source.objectiveSense,
                publication).use { descent ->
                assertNull(descent.advance(ExecutionControl.Never, Long.MAX_VALUE, 1L))
                val first = requireNotNull(publication.latest)
                val spent = worker.nativeWork

                val result = assertIs<OpenTheoryOptimum.Bounded>(
                    descent.advance(ExecutionControl.Never, Long.MAX_VALUE, -1L))

                assertEquals(first.version + 1L, publication.latest?.version)
                assertTrue(worker.nativeWork > spent)
                assertSame(result, descent.advance(ExecutionControl.Never, Long.MAX_VALUE, -1L))
            }
        }
    }

    @Test
    fun `a refuted strict improvement proves an attained optimum in source units`() {
        val source = assertIs<TranscendentalProblem>(admitSmt("(declare-const x Real) " +
            "(assert (= (exp x) (exp 1))) (maximize (+ (* 2 x) 3)) (check-sat)").source.originalSource)

        val execution = OpenTheoryPipeline.optimize(source.pipelineRequest())

        val optimum = assertIs<OpenTheoryOptimum.Optimal>(execution.result.result)
        assertEquals(BigFraction.ofLong(-5), optimum.value)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(5)), execution.result.acceptedIncumbent?.value)
        assertEquals("1", optimum.assignment.realValue(0))
    }

    @Test
    fun `an attained symbolic optimum reaches the function through mandatory objective aliases`() {
        val input = """
            (declare-const a Real)
            (declare-const b Real)
            (declare-const c Real)
            (declare-const x Real)
            (assert (>= x 1))
            (assert (<= x 2))
            (assert (= a b))
            (assert (= b c))
            (assert (= c (exp x)))
            (maximize a)
            (check-sat)
        """.trimIndent()
        val source = assertIs<TranscendentalProblem>(admitSmt(input).source.originalSource)

        val execution = OpenTheoryPipeline.optimize(source.pipelineRequest()).result

        val optimum = assertIs<OpenTheoryOptimum.ExactOptimal>(execution.result)
        val value = assertIs<SourceValue.Symbolic>(optimum.value)
        assertEquals("exp(2)", value.value.toExactString())
        assertEquals(value, execution.acceptedIncumbent?.value)
    }

    @Test
    fun `a failed source validation withholds the candidate and keeps the accepted point`() {
        val parsed = admitSmt("(declare-const x Real) (assert (>= (exp x) 2)) (minimize x) (check-sat)")
        var checked = 0
        val attachment = parsed.source.withWitnessValidator { _, _ ->
            if (++checked == 1) SourceEvidenceCheck.Checked else SourceEvidenceCheck.Unavailable("test decline")
        }
        val invocation = prepareSource(attachment, ExecutionOperation.OPTIMIZE)
        val accepted = ArrayList<BigFraction>()

        val execution = assertIs<SourceExecutionResult.TranscendentalOptimization>(SourceSetup.execute(
            SourceExecutionRequest(invocation, TranscendentalTheoryParams()),
            SourceExecutionCallbacks(onLinearIncumbent = { accepted += expWitnessValue(it) }),
        ))

        val result = assertIs<OpenTheoryOptimum.Bounded>(execution.result.result.result)
        assertEquals(2, checked)
        assertEquals(accepted.single(), result.value)
        assertEquals(TerminationReason.RepresentationDeclined, result.reason)
    }

    private fun expWitnessValue(publication: SourceIncumbentPublication): BigFraction {
        val value = assertIs<SourceValue.Rational>(publication.value).value
        assertEquals(value, publication.sample.symbolicReals?.single()?.rational)
        assertTrue(value > BigFraction.ZERO)
        var term = BigFraction.ONE
        var lower = term
        for (order in 1L..12L) {
            term = term * value * BigFraction.ofLong(order).reciprocal()
            lower += term
        }
        assertTrue(lower >= BigFraction.ofLong(2))
        return value
    }
}
