package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SourcePreparationExecutionTest {
    @Test
    fun `finite diagnostic requests should stop before publishing a witness`() {
        val invocation = prepareSource(admitSmt("(declare-const b Bool) (assert b)").source)
        val request = SourceExecutionRequest(invocation, ExecutionOptions(ExecutionOption.dryRunPresolve(true)))
        var points = 0

        val result = SourceSetup.execute(request,
            SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ points++ }, {})))

        assertIs<FiniteSolveOutcome.PreparedOnly>(assertFinite(result).outcome)
        assertTrue(request.prepareOnly)
        assertEquals(0, points)
    }

    @Test
    fun `linear diagnostics should retain preparation without consuming the node allowance`() {
        val invocation = prepareSource(admitSmt("(declare-const x Real) (assert (> x 0))").source)
        val original = (invocation.engineRoute as SourceProblemRoute.OpenTheory).request.model
        val budget = NodeBudget(0)
        val request = SourceExecutionRequest(invocation,
            ExecutionOptions(ExecutionOption.dryRunPresolve(true)), nodeBudget = budget)
        var points = 0

        val result = SourceSetup.execute(request,
            SourceExecutionCallbacks(onLinearIncumbent = { points++ }))

        val preparation = assertIs<NativeEvidence.Preparation>(result.evidence)
        assertSame(invocation, result.invocation)
        assertSame(original, preparation.originalProblem)
        assertEquals(1, preparation.result.model.numRealVars)
        assertFalse(preparation.result.infeasible)
        assertEquals(0L, budget.spent)
        assertEquals(0, points)
    }

    @Test
    fun `linear diagnostics should retain the spent phase allowance`() {
        val invocation = prepareSource(admitSmt("(declare-const x Real) (assert (> x 0))").source)
        val budget = PresolveBudget(7).apply { charge(7) }
        val request = SourceExecutionRequest(invocation,
            ExecutionOptions(ExecutionOption.dryRunPresolve(true)), presolveBudget = budget)

        assertIs<NativeEvidence.Preparation>(SourceSetup.execute(request).evidence)

        assertSame(budget, request.presolveBudget)
        assertEquals(7L, budget.allowance)
        assertTrue(budget.spent() >= 7)
    }

    @Test
    fun `an application finite factory should retain the diagnostic stop`() {
        val invocation = prepareSource(admitSmt("(declare-const b Bool) (assert b)").source)
        val request = SourceExecutionRequest(invocation,
            ExecutionOptions(ExecutionOption.dryRunPresolve(true)), finiteRequest = { shape ->
                SourceExecutionPolicy().finiteRequest(shape, FiniteEngine.BACKTRACK)
            })
        var points = 0

        val result = SourceSetup.execute(request,
            SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ points++ }, {})))

        assertIs<FiniteSolveOutcome.PreparedOnly>(assertFinite(result).outcome)
        assertEquals(0, points)
    }

    @Test
    fun `linear enumeration should decline before publishing a witness`() {
        val invocation = prepareSource(
            admitSmt("(declare-const x Real) (assert (> x 0))").source, ExecutionOperation.ENUMERATE,
        )
        var points = 0

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()),
            SourceExecutionCallbacks(onLinearIncumbent = { points++ }))

        assertEquals(TerminationReason.Unsupported, assertDeclined(result))
        assertEquals(0, points)
    }

    @Test
    fun `finite enumeration should retain both original Boolean assignments`() {
        val invocation = prepareSource(
            admitSmt("(declare-const b Bool)").source, ExecutionOperation.ENUMERATE, FiniteEngine.FIXED,
        )
        val values = mutableSetOf<Boolean>()

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()),
            SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ values += it.boolValue(0) }, {})))

        assertIs<FiniteSolveOutcome.Completed>(assertFinite(result).outcome)
        assertEquals(setOf(false, true), values)
    }
}
