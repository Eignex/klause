package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.SourcePlanView
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.util.cleanupOnFailure

// Metadata sufficient for portfolio policy admission and scheduling before an arm's concrete engine is constructed.
@InternalKlauseApi
class PortfolioWorkerDescriptor(
    val label: String,
    val armId: Int,
    val family: ArmFamily,
    val withInstructions: Boolean,
    val backtrackArm: BacktrackArm? = null,
    val role: String? = null,
    val auxiliaryProof: Boolean = false,
    val earlyCoreTrial: Boolean = false,
    val retainInitialProofCoverage: Boolean = false,
    val firstWitnessOnly: Boolean = false,
    val startAfterIncumbent: Boolean = false,
    val improvementOnly: Boolean = false,
    val standbyForLp: Boolean = false,
    val deferParallelMaterialization: Boolean = false,
    val restartingSearch: Boolean = false,
    val atomicOptimizationOpening: Boolean = false,
    val controlsObjectiveCutoff: Boolean = false,
    val permitsSourceProofs: Boolean = true,
    val sharing: Set<Contribution> = emptySet(),
    val sharedPools: SharedPools? = null,
    val optimalityGap: OptimalityGap? = null,
    val scorer: ObjectiveScorer? = null,
    val evidenceModel: ModelIdentity? = null,
    val executionAssumptions: Assumptions = Assumptions.None,
)

@InternalKlauseApi
class PortfolioArmFactory(
    private val preparedPlan: SourcePlanView,
    val armId: Int,
    val family: ArmFamily,
    private val binding: ((PortfolioWorker) -> SourceWorkerBinding)? = null,
    val descriptor: PortfolioWorkerDescriptor? = null,
    private val create: (PortfolioWorkerSlot) -> PortfolioWorker,
) {
    init {
        require(armId >= 0)
    }

    fun checkPlan(plan: SourcePlanView) {
        require(plan.samePlan(preparedPlan)) { "portfolio arm belongs to a different prepared invocation plan" }
    }

    fun bind(worker: PortfolioWorker, plan: SourcePlanView) {
        checkPlan(plan)
        binding?.invoke(worker)?.let { source ->
            require(source.preparedPlan?.samePlan(plan) == true) { "worker binding belongs to another source plan" }
            worker.bindSource(source)
        }
        require(worker.sourceBinding?.preparedPlan?.let { it.samePlan(plan) } != false) {
            "worker binding belongs to another source plan"
        }
    }

    @Suppress("TooGenericExceptionCaught")
    fun materialize(plan: SourcePlanView, slot: PortfolioWorkerSlot): PortfolioWorker {
        checkPlan(plan)
        val worker = create(slot)
        cleanupOnFailure({ worker.close() }) {
            require(worker.armId == armId) { "portfolio factory changed its composed arm identity" }
            worker.family = family
            if (descriptor?.startAfterIncumbent == true) worker.startAfterIncumbent = true
            bind(worker, plan)
            return worker
        }
    }
}

@InternalKlauseApi
data class StrategyArmSpec(
    val strategy: ExecutionStrategy,
    val armId: Int,
    val label: String,
    val lsArm: LocalSearchArm? = null,
) {
    constructor(strategy: ExecutionStrategy, route: String, armId: Int = strategy.arm) :
        this(strategy, armId, "${strategy.labelPrefix}+$route")

    fun factory(
        invocation: EngineInvocation,
        assumptions: Assumptions = invocation.assumptions,
        startAfterIncumbent: Boolean = false,
        create: (PortfolioWorkerSlot) -> PortfolioWorker,
    ): PortfolioArmFactory = factory(
        invocation.preparedPlan, invocation.model, assumptions,
        { SourceWorkerBinding(invocation, provesResults = it) }, startAfterIncumbent, create,
    )

    // Only complete search proves results of the source.
    fun factory(
        preparedPlan: SourcePlanView,
        model: ModelIdentity,
        assumptions: Assumptions,
        binding: (provesResults: Boolean) -> SourceWorkerBinding,
        startAfterIncumbent: Boolean,
        create: (PortfolioWorkerSlot) -> PortfolioWorker,
    ): PortfolioArmFactory {
        val proves = strategy == ExecutionStrategy.COMPLETE
        val descriptor = PortfolioWorkerDescriptor(
            label = label,
            armId = armId,
            family = strategy.family,
            withInstructions = !proves,
            startAfterIncumbent = startAfterIncumbent,
            permitsSourceProofs = proves,
            evidenceModel = model,
            executionAssumptions = assumptions,
        )
        return PortfolioArmFactory(
            preparedPlan, armId, strategy.family, { binding(it.permitsSourceProofs) }, descriptor, create,
        )
    }
}

@InternalKlauseApi
fun EngineInvocation.armFactory(
    armId: Int,
    family: ArmFamily,
    descriptor: PortfolioWorkerDescriptor? = null,
    create: (PortfolioWorkerSlot) -> PortfolioWorker,
): PortfolioArmFactory = PortfolioArmFactory(
    preparedPlan,
    armId,
    family,
    binding = { SourceWorkerBinding(this, provesResults = it.permitsSourceProofs) },
    descriptor = descriptor,
    create = create,
)

// Fans out [ExecutionStrategy.LOCAL_SEARCH] across ranked catalog recipes when a multi-core portfolio has room for
// multiple heuristic workers; single-core runs retain one arm with the route's default label and lead recipe.
@InternalKlauseApi
fun expandStrategyArms(
    strategies: List<ExecutionStrategy>,
    cores: Int,
    suffix: String,
    lsArms: List<LocalSearchArm>,
): List<StrategyArmSpec> {
    val lsCount = if (ExecutionStrategy.COMPLETE in strategies) cores - 1 else cores
    if (lsCount <= 1 || ExecutionStrategy.LOCAL_SEARCH !in strategies || lsArms.isEmpty()) {
        return strategies.map { StrategyArmSpec(it, suffix) }
    }
    var nextArmId = 0
    return buildList {
        for (strategy in strategies) {
            if (strategy != ExecutionStrategy.LOCAL_SEARCH) {
                add(StrategyArmSpec(strategy, suffix, nextArmId++))
            } else {
                for (i in 0 until lsCount) {
                    val arm = lsArms[i % lsArms.size]
                    val tag = if (i >= lsArms.size) "-${i + 1}" else ""
                    add(StrategyArmSpec(strategy, nextArmId++, "ls/${arm.label}+$suffix$tag", lsArm = arm))
                }
            }
        }
    }
}
