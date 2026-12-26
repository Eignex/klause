package com.eignex.klause.portfolio

import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.util.suppressing

// Metadata sufficient for portfolio policy admission and scheduling before an arm's concrete engine is constructed.
internal class PortfolioWorkerDescriptor(
    val label: String,
    val armId: Int,
    val family: ArmFamily,
    val withInstructions: Boolean,
    val backtrackArm: BacktrackArm? = null,
    val companionRole: CompanionRole? = null,
    val role: String? = null,
    val auxiliaryProof: Boolean = false,
    val earlyCoreTrial: Boolean = false,
    val retainInitialProofCoverage: Boolean = false,
    val firstWitnessOnly: Boolean = false,
    val startAfterIncumbent: Boolean = false,
    val improvementOnly: Boolean = false,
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
    val mayHaveBooleanProofRecipe: Boolean = false,
)

internal class PortfolioArmFactory(
    private val preparedPlan: PreparedSourcePlan,
    val armId: Int,
    val family: ArmFamily,
    private val binding: ((PortfolioWorker) -> SourceWorkerBinding)? = null,
    val descriptor: PortfolioWorkerDescriptor? = null,
    private val create: (PortfolioWorkerSlot) -> PortfolioWorker,
) {
    init {
        require(armId >= 0)
    }

    fun checkPlan(plan: PreparedSourcePlan) {
        require(plan === preparedPlan) { "portfolio arm belongs to a different prepared invocation plan" }
    }

    fun bind(worker: PortfolioWorker, plan: PreparedSourcePlan) {
        checkPlan(plan)
        binding?.invoke(worker)?.let { source ->
            require(source.preparedPlan === plan) { "worker binding belongs to another source plan" }
            worker.bindSource(source)
        }
        require(worker.sourceBinding?.preparedPlan?.let { it === plan } != false) {
            "worker binding belongs to another source plan"
        }
    }

    @Suppress("TooGenericExceptionCaught")
    fun materialize(plan: PreparedSourcePlan, slot: PortfolioWorkerSlot): PortfolioWorker {
        checkPlan(plan)
        val worker = create(slot)
        try {
            require(worker.armId == armId) { "portfolio factory changed its composed arm identity" }
            worker.family = family
            bind(worker, plan)
            return worker
        } catch (failure: Throwable) {
            failure.suppressing { worker.close() }
            throw failure
        }
    }
}
