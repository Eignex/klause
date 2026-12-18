package com.eignex.klause.solver.pipeline

import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.WorkerEligibility
import com.eignex.klause.portfolio.WorkerProofAuthority
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration.Companion.milliseconds

internal class FiniteNumericalOptions(
    val params: TheoryParams = TheoryParams(),
    val frontierProofLearning: SourceProofLearning = SourceProofLearning.Automatic,
    val frontierBranching: SourceReliabilityBranching = SourceReliabilityBranching.Automatic,
    val numericalRepairCheck: NumericalRepairValidation? = null,
)

internal class FiniteCompanionControls(
    val params: TheoryParams? = null,
    val incumbentCompletionCheck: ((Sample, BigFraction, ExecutionControl) -> Boolean)? = null,
    val adaptiveRepair: Boolean = false,
    val onJointRepair: ((String, Long, JointRepairObservation) -> Unit)? = null,
    val frontierProofLearning: SourceProofLearning = SourceProofLearning.Automatic,
    val frontierBranching: SourceReliabilityBranching = SourceReliabilityBranching.Automatic,
    val numericalRepairCheck: NumericalRepairValidation? = null,
)

// Admission, construction, arm order, preparation telemetry and scheduler shares of the companions; the finite
// portfolio only places them.
internal class FiniteCompanionArms private constructor(
    private val controls: FiniteCompanionControls,
    private val preparation: FiniteNumericalCompanions.Preparation?,
    private val companions: FiniteNumericalCompanions?,
    private val gap: OptimalityGap?,
    private val numericalRepair: NumericalRepairArm?,
) {
    val incumbents: PortfolioIncumbents<BigFraction>? get() = companions?.incumbents ?: numericalRepair?.incumbents
    val guidanceIncumbents: PortfolioIncumbents<BigFraction>? get() = companions?.incumbents

    // Seed positions the leading numerical arm shifts the finite workers by.
    val finiteSeedOffset: Int get() = if (companions == null) 0 else 1

    val preparationStages: Map<String, Long> get() = preparation?.let {
        mapOf("finiteCompanionPreparationAttempts" to 1L,
            "finiteCompanionPreparationNs" to it.elapsedNanos,
            "finiteCompanionPreparationReady" to if (companions != null) 1L else 0L,
            "finiteCompanionPreparationUnavailable" to if (companions == null) 1L else 0L)
    }.orEmpty()

    val objectiveBound: (() -> SourceEvidence?)? get() = companions?.let { { it.objectiveBound } }

    // The numerical arm first, joint repair after the finite workers.
    fun arrange(plan: PreparedSourcePlan, finite: List<PortfolioArmFactory>): List<PortfolioArmFactory> {
        numericalRepair?.let { return finite + it.factory(plan, finite.size) }
        val additional = companions?.factories(plan, finite.size, gap = gap).orEmpty()
        return additional.take(1) + finite + additional.drop(1)
    }

    fun bindWorkers(workers: List<PortfolioWorker>) {
        if (companions != null && controls.params?.sourceIncumbentCompletion == true) {
            for (worker in workers) if (worker.controlsObjectiveCutoff) worker.canonicalIncumbentIsCutoff = true
        }
    }

    // Joint repair keeps 30% of scheduled search time before the first incumbent.
    fun reserve(workers: List<PortfolioWorker>, finite: DoubleArray): DoubleArray {
        if (companions == null && numericalRepair == null) return finite
        val shares = if (finite.isEmpty()) DoubleArray(workers.size) else finite
        shares[workers.indexOfFirst { it.label == JOINT_REPAIR }] = 0.3
        return shares
    }

    // The numerical arm gets three initial turns.
    fun probeWeights(workers: List<PortfolioWorker>): IntArray? = if (companions == null) null
    else IntArray(workers.size) { arm -> if (workers[arm].label == NUMERICAL_TRAVERSAL) 3 else 1 }

    companion object {
        const val NUMERICAL_TRAVERSAL = "numerical/finite-companion"
        const val JOINT_REPAIR = "ls/finite-joint-companion"

        @Suppress("LongParameterList")
        fun assemble(
            problem: BakedProblem,
            scenario: PortfolioScenario,
            objective: LinearObjective?,
            controls: FiniteCompanionControls,
            cancellation: ExecutionControl,
            onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        ): FiniteCompanionArms {
            val repairCheck = controls.numericalRepairCheck
            val params = controls.params.takeIf { repairCheck == null }
            val eligibility = params?.let { finiteNumericalCompanionEligibility(problem, scenario, objective, it) }
            if (controls.adaptiveRepair && repairCheck == null && params?.sourceIncumbentCompletion != true) {
                pipelineConfigError(
                    "companion-repair=adaptive requires source-incumbent-completion for numerical companions",
                )
            }
            val comparison: ((SearchEvent.CompanionComparison) -> Unit)? =
                if (scenario.reportPortfolioProgress && onEvent != null) { event -> onEvent(JOINT_REPAIR, event) }
                else null
            val observation: ((Long, JointRepairObservation) -> Unit)? = controls.onJointRepair?.let { report ->
                { seed, observation -> report(JOINT_REPAIR, seed, observation) }
            }
            val adaptive = controls.adaptiveRepair
            val preparation = if (eligibility?.admitted == true) {
                FiniteNumericalCompanions.prepare(problem, requireNotNull(objective), requireNotNull(params),
                    cancellation, eligibility.requirements.construction,
                    controls.incumbentCompletionCheck, adaptiveRepair = adaptive, onComparison = comparison,
                    onObservation = observation, frontierProofLearning = controls.frontierProofLearning,
                    frontierBranching = controls.frontierBranching, reproducible = scenario.reproducible)
            } else null
            val companions = preparation?.companions
            eligibility?.let { reportAdmission(it, companions, onEvent) }
            val repair = if (repairCheck != null && controls.params != null) {
                prepareNumericalRepair(problem, scenario, objective, controls, cancellation, repairCheck, onEvent)
            } else null
            return FiniteCompanionArms(controls, preparation, companions, scenario.optimalityGap, repair)
        }

        private fun prepareNumericalRepair(problem: BakedProblem, scenario: PortfolioScenario,
            objective: LinearObjective?, controls: FiniteCompanionControls, cancellation: ExecutionControl,
            validation: NumericalRepairValidation, onEvent: ((String, SearchEvent) -> Unit)?,
        ): NumericalRepairArm? {
            val params = requireNotNull(controls.params)
            val eligibility = finiteNumericalCompanionEligibility(problem, scenario, objective, params)
            val requirements = eligibility.requirements.copy(authority = WorkerProofAuthority.WITNESS_ONLY,
                construction = eligibility.requirements.construction.copy(sliceMillis = 250,
                    lpWorkLimit = params.sourceLpWorkLimit, allocationLimit = params.sourceLpAllocationLimit))
            val declines = eligibility.declines
            onEvent?.invoke("portfolio", SearchEvent.WorkerAdmission(JOINT_REPAIR, declines.isEmpty(),
                requirements.toString(), declines, selected = declines.isEmpty()))
            if (declines.isNotEmpty()) return null
            val maximumSliceInstructions = (scenario.maxSliceWork * LS_INSTRUCTIONS_PER_WORK).toLong().coerceAtLeast(1L)
            return NumericalRepairArm(problem, requireNotNull(objective), params, cancellation, requirements,
                validation, maximumSliceInstructions, controls, scenario.reproducible)
        }

        private fun reportAdmission(
            eligibility: WorkerEligibility,
            companions: FiniteNumericalCompanions?,
            onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        ) {
            val declines = if (eligibility.admitted && companions == null) listOf("complete-affine-capture-unavailable")
            else eligibility.declines
            val frontier = eligibility.requirements
            val repair = frontier.copy(authority = WorkerProofAuthority.WITNESS_ONLY,
                construction = frontier.construction.copy(sliceMillis = 250))
            for ((label, requirements) in listOf(NUMERICAL_TRAVERSAL to frontier, JOINT_REPAIR to repair)) {
                onEvent?.invoke("portfolio", SearchEvent.WorkerAdmission(label, declines.isEmpty(),
                    requirements.toString(), declines, selected = declines.isEmpty()))
            }
        }
    }
}

private class NumericalRepairArm(
    private val model: BakedProblem,
    private val objective: LinearObjective,
    private val params: TheoryParams,
    private val cancellation: ExecutionControl,
    private val requirements: com.eignex.klause.portfolio.WorkerRequirements,
    private val validation: NumericalRepairValidation,
    private val maximumSliceInstructions: Long,
    private val controls: FiniteCompanionControls,
    private val reproducible: Boolean = false,
) {
    val incumbents = PortfolioIncumbents.exact(objective)

    fun factory(plan: PreparedSourcePlan, arm: Int): PortfolioArmFactory {
        val identity = ModelIdentity.of(model, objective)
        val binding = EngineInvocation(plan, identity, objective)
        return PortfolioArmFactory(plan, arm, ArmFamily.LocalSearch,
            binding = { SourceWorkerBinding(binding, sharingInvocation = binding, provesResults = false) }) { slot ->
            val cost = requirements.construction
            val limits = params.copy(randomSeed = slot.seed, nodeBudget = slot.nodeBudget,
                cancellation = cancellation or params.cancellation or slot.cancellation,
                sourceLpWorkLimit = requireNotNull(cost.lpWorkLimit),
                sourceLpAllocationLimit = requireNotNull(cost.allocationLimit))
            val repair = NumericalJointRepair(model, objective, limits, validation.accept,
                maximumSliceInstructions = maximumSliceInstructions,
                leafToleranceModel = validation.leafToleranceModel) {
                incumbents.exchange.current()?.assignment
            }
            val label = FiniteCompanionArms.JOINT_REPAIR
            val worker = exactNeighborhoodWorker(label, arm, objective, limits.cancellation, limits.timeout,
                { repair.exhausted }, open = { repair.neighborhood(controls.adaptiveRepair) })
            val activeMillis = requireNotNull(cost.activeMillis)
            val active = activeMillis.milliseconds
            val activeWork = companionWorkAllowance(activeMillis)
            PortfolioWorker.ofMinimize(label, arm, countsInstructions = true, resumable = {
                val search = requireNotNull(worker.newResumableSearch(incumbents::bound))
                BoundedCompanionSearch(search, "finiteNumericalJointRepair", activeLimit = active,
                    activeWorkLimit = if (reproducible) activeWork else null)
            }) { _, _, _, _ -> error("numerical joint repair runs only by slice") }
                .bindEvidence(identity, provesResults = false)
        }
    }
}
