package com.eignex.klause.portfolio

import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.evidence.QuadraticEngineInvocation
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.util.numbers.BigFraction

internal fun PortfolioInvocation(
    preparedPlan: PreparedSourcePlan,
    factories: List<PortfolioArmFactory>,
    controls: PortfolioInvocationControls,
    evidence: PortfolioEvidence,
    objective: LinearObjective? = null,
    onFault: ((ArmFault) -> Unit)? = null,
    optimizationIncumbents: PortfolioIncumbents<BigFraction>? = null,
    policy: (List<PortfolioWorker>) -> PortfolioInvocationPolicy = { PortfolioInvocationPolicy() },
): PortfolioInvocation = PortfolioInvocation(
    preparedPlan.planView,
    factories,
    controls,
    evidence,
    objective,
    onFault,
    optimizationIncumbents,
    policy,
)

internal fun PortfolioArmFactory(
    preparedPlan: PreparedSourcePlan,
    armId: Int,
    family: ArmFamily,
    binding: ((PortfolioWorker) -> SourceWorkerBinding)? = null,
    descriptor: PortfolioWorkerDescriptor? = null,
    create: (PortfolioWorkerSlot) -> PortfolioWorker,
): PortfolioArmFactory = PortfolioArmFactory(
    preparedPlan.planView,
    armId,
    family,
    binding,
    descriptor,
    create,
)

internal fun SourceWorkerBinding(
    model: ModelIdentity,
    invocation: EngineInvocation? = null,
    sharingInvocation: EngineInvocation? = null,
    scope: SourceScope? = invocation?.scope,
    provesResults: Boolean = true,
    preparedPlan: PreparedSourcePlan,
    quadraticInvocation: QuadraticEngineInvocation? = null,
): SourceWorkerBinding = SourceWorkerBinding(
    model,
    invocation,
    sharingInvocation,
    scope,
    provesResults,
    preparedPlan.planView,
    quadraticInvocation,
)

internal fun StrategyArmSpec.factory(
    preparedPlan: PreparedSourcePlan,
    model: ModelIdentity,
    assumptions: Assumptions,
    binding: (provesResults: Boolean) -> SourceWorkerBinding,
    startAfterIncumbent: Boolean,
    create: (PortfolioWorkerSlot) -> PortfolioWorker,
): PortfolioArmFactory = factory(
    preparedPlan.planView,
    model,
    assumptions,
    binding,
    startAfterIncumbent,
    create,
)
