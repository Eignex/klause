package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.TranscendentalProblem

private val transcendentalOptimizationUnavailable = ComponentStrategySupport(
    ProcedureCompleteness.UNAVAILABLE, emptySet(),
    listOf(ExecutionDecline(ExecutionDeclineCause.OBJECTIVE, "transcendental")),
)

internal fun transcendentalExecutionContract(): ComponentExecutionContract = ComponentExecutionContract(
    ComponentStrategySupport(ProcedureCompleteness.WITNESS_SEARCH,
        setOf(ExecutionClaimAuthority.WITNESS, ExecutionClaimAuthority.REFUTATION)),
    ComponentStrategySupport(ProcedureCompleteness.WITNESS_SEARCH, witnessAuthority),
    optimization = ComponentStrategySupport(ProcedureCompleteness.WITNESS_SEARCH,
        setOf(ExecutionClaimAuthority.WITNESS, ExecutionClaimAuthority.REFUTATION, ExecutionClaimAuthority.OPTIMALITY)),
    localOptimization = transcendentalOptimizationUnavailable,
    adaptiveOptimization = transcendentalOptimizationUnavailable,
)

internal val transcendentalOperations = setOf(ExecutionOperation.SATISFY, ExecutionOperation.OPTIMIZE)

internal fun TranscendentalProblem.prepareTranscendentalExecutionPlan(): PreparedSourcePlan = PreparedSourcePlan(
    this, PreparedExecution.Transcendental(this),
    listOf(
        ExecutionComponentDescriptor(
            "transcendental",
            ComponentResponsibility.COMPLETION,
            emptyList(),
            integerCoordinates,
            realCoordinates,
            (0 until boolCount).toList(),
            transcendentalExecutionContract(),
        )
    ),
    boolCount, integerCoordinates.size, realCoordinates.size,
    integerCoordinates = integerCoordinates, realCoordinates = realCoordinates,
    operations = transcendentalOperations,
)
