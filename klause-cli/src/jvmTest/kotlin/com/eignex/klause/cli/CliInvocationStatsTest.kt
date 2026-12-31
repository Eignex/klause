package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.driver.sourceSolvable
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class CliInvocationStatsTest {

    @Test
    fun `timed out deferred SMT preparation should return a timeout decline`() {
        val script = """
            (set-logic QF_BV)
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (assert (= (bvadd a b) #x01))
            (check-sat)
        """.trimIndent()
        val clock = TestTimeSource()
        val deadline = clock.markNow() + 10.milliseconds
        var polls = 0
        val stop = object : Cancellation {
            override fun isCancelled(): Boolean {
                if (++polls > 5) clock += 20.milliseconds
                return deadline.hasPassedNow()
            }

            override fun deadline() = deadline
        }
        val context = RunContext(
            CliOptions(engine = "cp"),
            deadline = stop,
            presolveTimeCancellationOverride = ExecutionControl.Never,
        )
        val solvable = attachedSourceSolvable(
            SourceAttachment(SmtLib.parse(script), ProblemSettings()),
            context,
            { "" },
        )
        val invocation = requireNotNull(solvable.sourceInvocation)
        assertEquals(TerminationReason.Timeout, invocation.declineReason)

        val execution = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()))

        assertNull(execution.evidence)
        assertEquals(TerminationReason.Timeout, execution.reason)
    }

    @Test
    fun `resource declined component layout should return a cancellation outcome`() {
        val factors = List(8) { index ->
            Linear.real(
                intArrayOf(),
                doubleArrayOf(),
                intArrayOf(index, index + 1),
                doubleArrayOf(1.0, 1.0),
                LinearOp.LE,
                10.0,
            )
        }
        val model = Problem.of(
            0,
            0,
            emptyArray(),
            factors,
            numRealVars = 9,
            realLower = DoubleArray(9) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(9) { Double.POSITIVE_INFINITY },
        )
        var polls = 0
        val context = RunContext(CliOptions(engine = "cp"), deadline = Cancellation { ++polls > 5 })
        val solvable = sourceSolvable(model, null, false, context, { "" }, { "" })
        val invocation = requireNotNull(solvable.sourceInvocation)
        assertEquals(TerminationReason.BudgetExhausted, invocation.declineReason)

        val execution = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()))
        assertNull(execution.work)
        val open = assertIs<NativeEvidence.Open>(execution.evidence)
        val satisfy = assertIs<OpenTheoryExecution.Satisfy>(open.execution)
        val outcome = assertIs<OpenTheoryResult.Unknown>(satisfy.result)

        assertEquals(TerminationReason.Cancelled, outcome.reason)
    }
}
