package com.eignex.klause.solver.execution

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.theory.QuadraticOptimizationExecution
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

// Each function asserts which kind of run a result comes from and returns that run's payload.

internal fun assertFinite(result: SourceExecutionResult, message: String? = null): FiniteSolveResult =
    assertIs<NativeEvidence.Finite>(result.evidence, message).result

internal fun assertLinear(result: SourceExecutionResult): OpenTheoryExecution {
    assertNull(result.work)
    return assertIs<NativeEvidence.Open>(result.evidence).execution
}

internal fun assertPolynomial(result: SourceExecutionResult): OpenTheoryResult {
    assertIs<RouteWork.Polynomial>(result.work)
    return assertSatisfaction(result)
}

internal fun assertTranscendental(result: SourceExecutionResult): OpenTheoryResult {
    assertIs<RouteWork.Transcendental>(result.work)
    return assertSatisfaction(result)
}

internal fun assertTranscendentalOptimization(result: SourceExecutionResult): OpenTheoryExecution.Optimize {
    assertIs<RouteWork.Transcendental>(result.work)
    return assertIs<OpenTheoryExecution.Optimize>(assertIs<NativeEvidence.Open>(result.evidence).execution)
}

// A satisfaction run over linear, polynomial or function constraints.
internal fun assertSatisfaction(result: SourceExecutionResult): OpenTheoryResult =
    assertIs<OpenTheoryExecution.Satisfy>(assertIs<NativeEvidence.Open>(result.evidence).execution).result

internal fun assertQuadratic(result: SourceExecutionResult): QuadraticOptimizationExecution =
    assertIs<NativeEvidence.Quadratic>(result.evidence).execution

// Without an engine run, only a decline records a reason.
internal fun assertDeclined(result: SourceExecutionResult): TerminationReason {
    assertNull(result.evidence)
    return assertNotNull(result.reason)
}

internal fun assertRefuted(result: SourceExecutionResult, message: String? = null) {
    assertNull(result.evidence, message)
    assertNull(result.reason, message)
}
