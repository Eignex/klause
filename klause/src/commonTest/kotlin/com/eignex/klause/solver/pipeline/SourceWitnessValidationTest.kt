package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.formats.smtlib.SmtSourceCheck
import com.eignex.klause.formats.smtlib.SmtValue
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.formats.smtlib.withSourceWitnessValidation
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.execution.assertQuadratic
import com.eignex.klause.solver.execution.assertSatisfaction
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.backtrackRequest
import com.eignex.klause.solver.pipeline.finite.solve
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertIsNot
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SourceWitnessValidationTest {
    private fun execute(invocation: PreparedSourceInvocation, callbacks: SourceExecutionCallbacks) =
        SourceSetup.execute(
            SourceExecutionRequest(
                invocation, finiteRequest = { backtrackRequest(it) }, presolveConfig = PresolveConfig.NONE,
            ),
            callbacks,
        )

    // The result beside the number of finite, linear and quadratic points published on the way.
    private fun executeCounting(invocation: PreparedSourceInvocation): Pair<SourceExecutionResult, Int> {
        var publications = 0
        val result = execute(invocation, SourceExecutionCallbacks(
            finite = FiniteSolveCallbacks({ publications++ }, { publications++ }),
            onLinearIncumbent = { publications++ }, onQuadraticIncumbent = { publications++ }))
        return result to publications
    }

    @Test
    fun `source checking should charge the solve accounting owner`() {
        for (text in listOf("(declare-const b Bool) (assert b)",
            "(declare-const x Real) (assert (> x 0.0))")) {
            var charged = 0L
            var checked = 0L
            val control = ExecutionControl(accounting = WorkMeter { charged += it })
            val source = admitSmt(text).source.withWitnessValidator { _, cancellation ->
                val before = charged
                cancellation.charge(7L)
                checked = charged - before
                SourceEvidenceCheck.Checked
            }
            val invocation = prepareSource(source)

            SourceSetup.execute(SourceExecutionRequest(invocation,
                finiteRequest = { backtrackRequest(it, BacktrackParams(randomSeed = 0L, cancellation = control)) },
                theory = TheoryParams(cancellation = control), presolveConfig = PresolveConfig.NONE))

            assertEquals(7L, checked)
        }
    }

    @Test
    fun `rejecting source checks should withhold finite open and native witnesses`() {
        for (text in listOf("(declare-const b Bool) (assert b)",
            "(declare-const x Real) (assert (= x 1.0))",
            "(declare-const x Real) (assert (= (^ x 3) 1.0))")) {
            val parsed = admitSmt(text).copy(sourceChecks = listOf(SmtSourceCheck { false }))
                .withSourceWitnessValidation()
            val invocation = prepareSource(parsed.source)

            val (result, publications) = executeCounting(invocation)

            if (result.evidence is NativeEvidence.Finite) {
                val finite = assertFinite(result)
                val outcome = assertIs<FiniteSolveOutcome.Completed>(finite.outcome)
                assertEquals(FiniteSolveVerdict.UNKNOWN, outcome.verdict)
                assertNull(outcome.bestSample)
                assertNull(finite.evidence.nativeSourceResult)
                assertNull(finite.evidence.nativeSourceMinimum)
            } else {
                assertIsNot<RouteWork.Transcendental>(result.work)
                assertIs<OpenTheoryResult.Unknown>(assertSatisfaction(result))
            }
            assertEquals(0, publications)
        }
    }

    @Test
    fun `interrupted source checks should withhold finite open and native witnesses`() {
        for (text in listOf("(declare-const b Bool) (assert b)",
            "(declare-const x Real) (assert (= x 1.0))",
            "(declare-const x Real) (assert (= (^ x 3) 1.0))")) {
            val parsed = admitSmt(text).copy(sourceChecks = listOf(SmtSourceCheck {
                throw CancellationException("check interrupted")
            })).withSourceWitnessValidation()
            val invocation = prepareSource(parsed.source)
            var publications = 0

            val result = execute(invocation, SourceExecutionCallbacks(
                finite = FiniteSolveCallbacks({ publications++ }, { publications++ })))

            if (result.evidence is NativeEvidence.Finite) {
                val outcome = assertIs<FiniteSolveOutcome.Completed>(assertFinite(result).outcome)
                assertEquals(FiniteSolveVerdict.UNKNOWN, outcome.verdict)
            } else {
                assertIsNot<RouteWork.Transcendental>(result.work)
                val unknown = assertIs<OpenTheoryResult.Unknown>(assertSatisfaction(result))
                assertEquals(TerminationReason.Cancelled, unknown.reason)
            }
            assertEquals(0, publications)
        }
    }

    @Test
    fun `finite shape execution should enforce attachment checks without the source facade`() {
        val parsed = admitSmt("(declare-const b Bool) (assert b)")
        val attachment = parsed.source.withWitnessValidator { _, _ -> SourceEvidenceCheck.Rejected("invalid source") }
        val invocation = prepareSource(attachment)
        var publications = 0

        val result = FinitePipeline.solve(
            backtrackRequest(invocation.finiteShape()), FiniteSolveCallbacks({ publications++ }, { publications++ }),
        )

        assertEquals(FiniteSolveVerdict.UNKNOWN, assertIs<FiniteSolveOutcome.Completed>(result.outcome).verdict)
        assertEquals(0, publications)
    }

    @Test
    fun `rejected attachment checks should not contaminate another attachment over the same source`() {
        val parsed = admitSmt("(declare-const b Bool) (assert b)")
        val rejected = parsed.source.withWitnessValidator { _, _ -> SourceEvidenceCheck.Rejected("invalid source") }
        val accepted = parsed.source.withWitnessValidator { _, _ -> SourceEvidenceCheck.Checked }
        val first = prepareSource(rejected)
        val second = prepareSource(accepted)

        val refused = FinitePipeline.solve(backtrackRequest(first.finiteShape()), FiniteSolveCallbacks({}, {}))
        val allowed = FinitePipeline.solve(backtrackRequest(second.finiteShape()), FiniteSolveCallbacks({}, {}))

        assertEquals(FiniteSolveVerdict.UNKNOWN, assertIs<FiniteSolveOutcome.Completed>(refused.outcome).verdict)
        assertEquals(FiniteSolveVerdict.SAT, assertIs<FiniteSolveOutcome.Completed>(allowed.outcome).verdict)
    }

    @Test
    fun `source checking should poll the solve allowance instead of the admission allowance`() {
        val parsed = admitSmt("(declare-const b Bool) (assert b)")
        var stopped = false
        val checked = parsed.copy(sourceChecks = listOf(SmtSourceCheck { values ->
            stopped = true
            values.checkpoint()
            true
        })).withSourceWitnessValidation()
        val invocation = prepareSource(checked.source)

        val params = BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { stopped })
        val result = FinitePipeline.solve(
            backtrackRequest(invocation.finiteShape(), params), FiniteSolveCallbacks({}, {}),
        )

        assertTrue(stopped)
        assertEquals(FiniteSolveVerdict.UNKNOWN, assertIs<FiniteSolveOutcome.Completed>(result.outcome).verdict)
    }

    @Test
    fun `an interrupted last check should keep the point a finite run published`() {
        val source = admitSmt("(declare-const b Bool) (assert b)").source
            .withWitnessValidator { _, _ -> SourceEvidenceCheck.Checked }
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE,
            objective = LinearObjective(boolWeights = longArrayOf(1L)))
        var published = 0
        val params = BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { published > 0 })

        val result = FinitePipeline.solve(backtrackRequest(invocation.finiteShape(), params),
            FiniteSolveCallbacks({ published++ }, { published++ }))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(1, published)
        assertEquals(FiniteSolveVerdict.BEST_FOUND, outcome.verdict)
        assertEquals(true, outcome.bestSample?.boolValue(0))
    }

    @Test
    fun `rejecting source checks should withhold finite open and native optimum claims`() {
        for (text in listOf("(declare-const b Bool) (assert b)",
            "(declare-const x Real) (assert (>= x 0.0))",
            "(declare-const x Real) (assert (= (^ x 3) 1.0))")) {
            val parsed = admitSmt(text).copy(sourceChecks = listOf(SmtSourceCheck { false }))
                .withSourceWitnessValidation()
            val objective = LinearObjective(boolWeights = LongArray(parsed.boolVarNames.size) { 1L },
                realCoefficients = DoubleArray(parsed.realVarNames.size) { 1.0 })
            val invocation = prepareSource(parsed.source, ExecutionOperation.OPTIMIZE, objective = objective)

            val (result, publications) = executeCounting(invocation)

            if (result.evidence is NativeEvidence.Finite) {
                val finite = assertFinite(result)
                val outcome = assertIs<FiniteSolveOutcome.Completed>(finite.outcome)
                assertEquals(FiniteSolveVerdict.UNKNOWN, outcome.verdict)
                assertNull(finite.evidence.nativeSourceMinimum)
            } else when (val evidence = result.evidence) {
                is NativeEvidence.Open -> {
                    assertIsNot<RouteWork.Transcendental>(result.work)
                    val optimum = assertIs<OpenTheoryOptimum.Bounded>(
                        assertIs<OpenTheoryExecution.Optimize>(evidence.execution).result)
                    assertNull(optimum.incumbent)
                    assertNull(optimum.linearResult)
                }
                is NativeEvidence.Quadratic ->
                    assertIs<QuadraticOptimizationResult.Unknown>(evidence.execution.result)
                else -> error("unexpected source result")
            }
            assertEquals(0, publications)
        }
    }

    @Test
    fun `source checks and reconstruction should read identical certified real terms`() {
        val cases = listOf(
            "(assert (= x (/ 1.0 2.0)))" to "(/ 1.0 2.0)",
            "(assert (> x 0.0)) (assert (= (* x x) 2.0))" to "(root-obj ",
            "(assert (= x (log 2.0)))" to "((_ klause-real log) ",
        )
        for ((assertions, prefix) in cases) {
            val observed = mutableListOf<String>()
            val parsed = admitSmt("(declare-const x Real) $assertions")
                .copy(sourceChecks = listOf(SmtSourceCheck { values ->
                    val term = values.real("x")
                    observed += term
                    term.startsWith(prefix) && values.value("x") == SmtValue.Real(term)
                })).withSourceWitnessValidation()
            val invocation = prepareSource(parsed.source)

            val result = SourceSetup.execute(SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.NONE))

            val verdict = assertSatisfaction(result)
            val witness = assertIs<OpenTheoryResult.Sat>(verdict).assignment
            assertTrue(observed.isNotEmpty())
            val model = parsed.reconstructModel(witness)
            assertEquals(SmtValue.Real(observed.last()), model.values.single().second)
        }
    }

    @Test
    fun `quadratic incumbent checks should retain algebraic sample coordinates`() {
        val observed = mutableListOf<String>()
        val parsed = admitSmt("(declare-const x Real) (assert (> x 0.0)) " +
            "(assert (= (* x x) 2.0)) (minimize (* x x))")
            .copy(sourceChecks = listOf(SmtSourceCheck { values ->
                val term = values.real("x")
                observed += term
                term.startsWith("(root-obj ")
            })).withSourceWitnessValidation()
        val invocation = SourceSetup.prepare(SourceSetupRequest(parsed.source, FiniteEngine.BACKTRACK,
            requireNotNull(parsed.quadraticObjective)))
        var publications = 0

        val result = assertQuadratic(SourceSetup.execute(SourceExecutionRequest(invocation,
            presolveConfig = PresolveConfig.NONE), SourceExecutionCallbacks(onQuadraticIncumbent = { publications++ })))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result)
        assertTrue(publications > 0)
        val model = parsed.reconstructModel(optimum.incumbent.sample)
        assertEquals(SmtValue.Real(observed.last()), model.values.single().second)
    }
}
