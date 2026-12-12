package com.eignex.klause.presolve

import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl

internal fun <T> PresolveBudget?.observePreparation(
    stage: PresolvePreparationStage,
    lane: PresolveLane,
    input: Problem,
    cancellation: ExecutionControl,
    output: (T) -> Problem = { input },
    preserveControl: Boolean = false,
    action: (ExecutionControl, PresolveInvocation?) -> T,
): T {
    var current = input
    return observe(stage.name, lane, { current.presolveSize() }, stage) { invocation ->
        val token = if (preserveControl) cancellation else this?.preparationCancellation(cancellation) ?: cancellation
        val result = action(token, invocation)
        current = output(result)
        result
    }
}

internal fun PresolveInvocation?.preparationInterrupted() {
    this?.interrupted = true
}

internal fun PresolveInvocation?.preparationRefuted() {
    this?.outcome = PresolveInvocationOutcome.REFUTED
}
