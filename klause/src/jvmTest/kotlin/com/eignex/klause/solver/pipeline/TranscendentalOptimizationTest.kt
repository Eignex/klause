package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.result.TerminationReason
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

        private fun objectiveSource(declarations: String = "") = assertIs<TranscendentalProblem>(SmtLib.parse(
            "$declarations (declare-const x Real) (assert (>= (exp x) 2)) (minimize x) (check-sat)",
        ).source.originalSource)

        private fun finiteInvocation(): PreparedSourceInvocation {
            val factors = Problem(
                0, 2, arrayOf(IntDomain(0, 0), IntDomain(0, 1)), arrayOf(AllDifferent(intArrayOf(0, 1), 0, 2)),
                numRealVars = 1, realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
                realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            )
            val source = objectiveSource("(declare-const i Int) (declare-const j Int)").withFactors(factors)
            return SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, factors.settings),
                ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK))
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
        val meter = object : ExecutionControl() {
            override fun isCancelled(): Boolean = false
            override val accounting = WorkMeter { charged += it }
        }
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
        val source = assertIs<TranscendentalProblem>(SmtLib.parse("(declare-const x Real) " +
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
        val source = assertIs<TranscendentalProblem>(SmtLib.parse(input).source.originalSource)

        val execution = OpenTheoryPipeline.optimize(source.pipelineRequest()).result

        val optimum = assertIs<OpenTheoryOptimum.ExactOptimal>(execution.result)
        val value = assertIs<SourceValue.Symbolic>(optimum.value)
        assertEquals("exp(2)", value.value.toExactString())
        assertEquals(value, execution.acceptedIncumbent?.value)
    }

    @Test
    fun `an exact NL objective should prove its optimum at an irrational function argument`() {
        val input = """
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
            O0 0
            o44
            o39
            v0
            b
            4 2
        """.trimIndent()
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val source = assertIs<TranscendentalProblem>(AmplNl.parse(input, exact).source)

        val execution = OpenTheoryPipeline.optimize(source.pipelineRequest()).result

        val optimum = assertIs<OpenTheoryOptimum.ExactOptimal>(execution.result)
        val value = assertIs<SourceValue.Symbolic>(optimum.value)
        assertEquals("exp(root(2;[-2,0,1]))", value.value.toExactString())
        assertEquals("2", optimum.assignment.realValue(0))
    }

    @Test
    fun `a failed source validation withholds the candidate and keeps the accepted point`() {
        val parsed = SmtLib.parse("(declare-const x Real) (assert (>= (exp x) 2)) (minimize x) (check-sat)")
        var checked = 0
        val attachment = parsed.source.withWitnessValidator { _, _ ->
            if (++checked == 1) SourceEvidenceCheck.Checked else SourceEvidenceCheck.Unavailable("test decline")
        }
        val invocation = SourceSetup.prepare(SourceSetupRequest(attachment, ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK))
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
