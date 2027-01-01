package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
fun <T> PresolveBudget?.observePreparation(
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

@InternalKlauseApi
fun PresolveInvocation?.preparationInterrupted() {
    this?.interrupted = true
}

@InternalKlauseApi
fun PresolveInvocation?.preparationRefuted() {
    this?.outcome = PresolveInvocationOutcome.REFUTED
}
