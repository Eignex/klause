package com.eignex.klause.bench.profile

import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.execution.FinitePipelinePreparation
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.util.ExecutionControl

// The model source execution hands the backtrack engine for a source that minimizes [objective] or is only satisfied.
internal fun prepareFiniteModel(
    source: SourceAttachment,
    objective: LinearObjective?,
    stop: ExecutionControl,
    randomSeed: Long,
    presolveConfig: PresolveConfig? = null,
    presolveBudget: PresolveBudget? = null,
): FinitePipelinePreparation = SourceSetup.prepare(SourceSetupRequest(
    source, if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE,
    FiniteEngine.BACKTRACK, objective, cancellation = stop,
)).prepareFiniteModel(stop, randomSeed, presolveConfig, presolveBudget)

// Runs this invocation's presolve and builds no search worker.
internal fun PreparedSourceInvocation.prepareFiniteModel(
    stop: ExecutionControl,
    randomSeed: Long,
    presolveConfig: PresolveConfig? = null,
    presolveBudget: PresolveBudget? = null,
): FinitePipelinePreparation {
    val result = SourceSetup.execute(SourceExecutionRequest(
        this, SourceExecutionPolicy(), ExecutionOptions(ExecutionOption.dryRunPresolve(true)),
        randomSeed = randomSeed, cancellation = stop,
        presolveConfig = presolveConfig, presolveCancellation = stop, presolveBudget = presolveBudget,
    ))
    return (result.evidence as? NativeEvidence.Finite)?.result?.preparation
        ?: error("finite preparation requires a finite source; selected $executionKind")
}
