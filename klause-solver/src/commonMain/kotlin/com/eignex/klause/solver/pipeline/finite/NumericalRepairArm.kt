package com.eignex.klause.solver.pipeline.finite
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LINEAR_MIP_COP_DEFAULT_ARMS
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.WorkerConstructionCost
import com.eignex.klause.portfolio.WorkerEligibility
import com.eignex.klause.portfolio.WorkerFragment
import com.eignex.klause.portfolio.WorkerObjectiveView
import com.eignex.klause.portfolio.WorkerProofAuthority
import com.eignex.klause.portfolio.WorkerRequirements
import com.eignex.klause.portfolio.neighborhoodAlnsWorker
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.neighborhood.COMPANION_SLICE_WORK
import com.eignex.klause.solver.neighborhood.NumericalJointRepair
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.portfolio.lpCeiling
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.autoArms
import com.eignex.klause.util.ExecutionControl
import kotlin.time.Duration.Companion.milliseconds

private const val JOINT_REPAIR = "alns/finite-joint-companion"

// Joint repair and the check of the original source that each of its points must pass.
internal class NumericalRepairOptions(
    val params: TheoryParams,
    val accept: (Sample, ExecutionControl) -> Boolean,
)

// Seats joint repair behind the finite workers of a numerical optimization.
internal class NumericalRepairArm private constructor(
    private val model: BakedProblem,
    private val objective: LinearObjective,
    private val options: NumericalRepairOptions,
    private val cancellation: ExecutionControl,
    private val cost: WorkerConstructionCost,
    private val scenario: PortfolioScenario,
    private val tuning: EngineTuning,
) {
    val incumbents = PortfolioIncumbents.exact(objective)

    fun factory(plan: PreparedSourcePlan, arm: Int): PortfolioArmFactory {
        val identity = ModelIdentity.of(model, objective)
        val binding = EngineInvocation(plan, identity, objective)
        return PortfolioArmFactory(plan.planView, arm, ArmFamily.Lns,
            binding = { SourceWorkerBinding(binding, sharingInvocation = binding, provesResults = false) }) { slot ->
            val limits = options.params.withinCost(cost, slot, cancellation)
            val repair = NumericalJointRepair(model, objective, limits, options.accept,
                maximumSliceInstructions = (scenario.maxSliceWork * LS_INSTRUCTIONS_PER_WORK).toLong()
                    .coerceAtLeast(1L),
                tuning = tuning) {
                incumbents.exchange.current()?.assignment
            }
            val worker = neighborhoodAlnsWorker(JOINT_REPAIR, arm, ArmFamily.Lns, objective,
                limits.cancellation, limits.timeout,
                { repair.exhausted }, open = { repair.neighborhood() })
            val activeMillis = requireNotNull(cost.activeMillis)
            PortfolioWorker.ofMinimize(JOINT_REPAIR, arm, countsInstructions = true, resumable = {
                val search = requireNotNull(worker.newResumableSearch(incumbents::bound))
                BoundedCompanionSearch(search, "finiteNumericalJointRepair", activeLimit = activeMillis.milliseconds,
                    activeWorkLimit = if (scenario.reproducible) companionWorkAllowance(activeMillis) else null)
            }) { _, _, _, _ -> error("numerical joint repair runs only by slice") }
                .bindEvidence(identity, provesResults = false)
        }
    }

    // Joint repair keeps 30% of scheduled search time before the first incumbent.
    fun reserve(workers: List<PortfolioWorker>, finite: DoubleArray): DoubleArray {
        val repair = workers.indexOfFirst { it.label == JOINT_REPAIR }
        if (repair < 0) return finite
        val shares = if (finite.isEmpty()) DoubleArray(workers.size) else finite
        shares[repair] = 0.3
        return shares
    }

    companion object {
        // The arm, or null when the model or the scenario leaves joint repair out.
        fun admit(
            problem: BakedProblem,
            scenario: PortfolioScenario,
            objective: LinearObjective?,
            options: NumericalRepairOptions,
            cancellation: ExecutionControl,
            tuning: EngineTuning,
            onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        ): NumericalRepairArm? {
            val eligibility = numericalJointRepairEligibility(problem, scenario, objective, options.params)
            val requirements = eligibility.requirements
            onEvent?.invoke("portfolio", SearchEvent.WorkerAdmission(JOINT_REPAIR, eligibility.admitted,
                requirements.toString(), eligibility.declines, selected = eligibility.admitted))
            if (!eligibility.admitted) return null
            return NumericalRepairArm(problem, requireNotNull(objective), options, cancellation,
                requirements.construction, scenario, tuning)
        }
    }
}

private fun isAutomaticCompanionArmCount(scenario: PortfolioScenario): Boolean =
    scenario.arms == autoArms(scenario.cores) ||
        (scenario.cores == 1 && scenario.arms == LINEAR_MIP_COP_DEFAULT_ARMS)

private fun numericalJointRepairEligibility(
    problem: BakedProblem,
    scenario: PortfolioScenario,
    objective: LinearObjective?,
    params: TheoryParams,
): WorkerEligibility {
    val cost = WorkerConstructionCost(
        problem.numIntVars.toLong() + problem.numBoolVars + problem.numRealVars, problem.factors.size,
        lpWorkLimit = params.sourceLpWorkLimit, allocationLimit = params.sourceLpAllocationLimit,
        activeMillis = scenario.companionActiveMillis,
        sliceMillis = COMPANION_DEFAULT_SLICE_LIMIT.inWholeMilliseconds,
        sliceWork = COMPANION_SLICE_WORK,
    )
    val requirements = WorkerRequirements(
        WorkerFragment.AFFINE_MIXED, WorkerObjectiveView.CANONICAL, WorkerProofAuthority.WITNESS_ONLY, cost)
    val declines = buildList {
        if (scenario.kind != Kind.COP || objective == null) add("canonical-objective-required")
        if (scenario.engine != EngineMix.MIXED) add("mixed-pool-required")
        // An explicit recipe names its whole worker set.
        if (scenario.explicitArms || !isAutomaticCompanionArmCount(scenario) || scenario.customArms) {
            add("explicit-finite-recipe")
        }
        // Without both parts there is no residual for the LP to complete.
        if (problem.numIntVars + problem.numBoolVars == 0 || problem.numRealVars == 0) {
            add("integer-continuous-fragment-required")
        }
        // The LP has no row for any other relation, so its completions would ignore the constraint.
        if (problem.factors.any { !it.statesLinearRows }) add("linear-rows-required")
        // The LP completes the reals of every neighborhood.
        if (!scenario.lpCeiling.resolved(LpTechnique.BOUNDING)) add("lp-bounding-disabled")
        // The diagnostic schedule replays deterministic work, which this worker's elapsed budget does not provide.
        if (scenario.diagnosticWorkLimit != null) add("numerical-work-schedule-unsupported")
    }
    return WorkerEligibility(requirements, declines)
}

private val Factor.statesLinearRows: Boolean
    get() = when (val form = if (this is Linear && isImplied) guardedForm else linearForm) {
        is LinearForm.Conjunction, is LinearForm.Disjunction -> form.rows.isNotEmpty()
        is LinearForm.Relaxation, null -> false
    }

private fun TheoryParams.withinCost(
    cost: WorkerConstructionCost, slot: PortfolioWorkerSlot, stop: ExecutionControl,
): TheoryParams = copy(
    randomSeed = slot.seed, nodeBudget = slot.nodeBudget,
    cancellation = stop or cancellation or slot.cancellation,
    sourceLpWorkLimit = requireNotNull(cost.lpWorkLimit),
    sourceLpAllocationLimit = requireNotNull(cost.allocationLimit),
)
