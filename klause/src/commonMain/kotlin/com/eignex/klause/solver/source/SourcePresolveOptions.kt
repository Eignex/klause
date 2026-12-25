package com.eignex.klause.solver.source

import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.presolve.PresolveConfig

internal class SourcePresolveOptions(val config: PresolveConfig, val requested: Boolean)

internal fun ExecutionOptionValues.presolve(base: PresolveConfig): SourcePresolveOptions {
    val fraction = this[ExecutionOption.presolveAbortFraction]
    val rounds = this[ExecutionOption.presolveMaxRounds]
    val perVariable = this[ExecutionOption.presolveProbePerVar]
    val total = this[ExecutionOption.presolveProbeTotal]
    if (fraction != null && (!fraction.isFinite() || fraction !in 0.0..1.0)) {
        pipelineConfigError("presolve-abort-fraction expects a fraction in [0,1]")
    }
    for ((key, value) in listOf(
        "presolve-max-rounds" to rounds,
        "presolve-probe-per-var" to perVariable,
        "presolve-probe-total" to total,
    )) {
        if (value != null && value < 0) pipelineConfigError("$key expects a nonnegative integer")
    }
    val requested = fraction != null || rounds != null || perVariable != null || total != null
    if (!requested) return SourcePresolveOptions(base, false)
    return SourcePresolveOptions(
        base.withEffort(
            abortFraction = fraction ?: base.abortFraction,
            maxRounds = rounds ?: base.maxRounds,
            probeBudgetPerVar = perVariable ?: base.probeBudgetPerVar(),
            probeTotalBudget = total ?: base.probeTotalBudget(),
        ),
        true,
    )
}
