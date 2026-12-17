package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.localsearch.AcceptanceCriterion
import com.eignex.klause.localsearch.CostShaping
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchPreparation
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.WeightedClauseOccurrences
import com.eignex.klause.localsearch.schedule.Geometric
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.meta.alns.Alns
import com.eignex.klause.meta.alns.BacktrackRepair
import com.eignex.klause.meta.alns.DiffnOrderScope
import com.eignex.klause.meta.alns.WeightedAlns
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.pipeline.WeightedClauseRelaxation
import com.eignex.klause.solver.pipeline.finiteExactNeighborhoodWorker
import com.eignex.klause.solver.pipeline.fixedDiscreteSample
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.math.ln
import kotlin.random.Random

// Hybrid ALNS arm: each destroyed neighbourhood is repaired by a bounded backtrack LCG+LP solve under the
// pinned complement. Anytime only, it never claims completeness; on a CSP Alns degrades to its inner LS.
//
// nodeBudget must be passed explicitly because this arm builds its repair BacktrackParams itself; without it
// the bootstrap and repair searches neither count against the node cap nor stop at it. Each outer iteration
// also charges its flip allowance as LS moves, so a run whose repairs never search still stops at the cap.
internal class AlnsWorkerConfig private constructor(
    val profile: AlnsProfile,
    val nodeBudget: NodeBudget?,
    private val numericalCompletion: Boolean,
    private val toleranceCheck: ((Sample) -> Boolean)?,
    private val workScheduled: Boolean = false,
    private val sharingMemory: Boolean = false,
    private val sharingMemoryWork: Long = 32_768L,
    private val sharingMemoryScratch: Int = 4_096,
    private val sharingMemoryBytes: Long? = null,
    private val connectedRepairLp: LpConfig? = null,
    private val numericalLp: Boolean = false,
) :
    WorkerConfig {
    constructor(
        profile: AlnsProfile = AlnsProfile.Default,
        nodeBudget: NodeBudget? = null,
        numericalCompletion: Boolean = false,
    ) : this(profile, nodeBudget, numericalCompletion, null)

    fun withToleranceCheck(check: (Sample) -> Boolean): AlnsWorkerConfig =
        AlnsWorkerConfig(
            profile, nodeBudget, numericalCompletion, check,
            workScheduled, sharingMemory, sharingMemoryWork, sharingMemoryScratch, sharingMemoryBytes,
            connectedRepairLp, numericalLp,
        )

    override fun withNodeBudget(budget: NodeBudget): WorkerConfig =
        AlnsWorkerConfig(
            profile, budget, numericalCompletion, toleranceCheck,
            workScheduled, sharingMemory, sharingMemoryWork, sharingMemoryScratch, sharingMemoryBytes,
            connectedRepairLp, numericalLp,
        )

    fun withNumericalCompletion(): AlnsWorkerConfig =
        AlnsWorkerConfig(
            profile, nodeBudget, true, toleranceCheck,
            workScheduled, sharingMemory, sharingMemoryWork, sharingMemoryScratch, sharingMemoryBytes,
            connectedRepairLp, numericalLp,
        )

    override fun withNumericalLp(): AlnsWorkerConfig =
        AlnsWorkerConfig(
            profile, nodeBudget, numericalCompletion, toleranceCheck,
            workScheduled, sharingMemory, sharingMemoryWork, sharingMemoryScratch, sharingMemoryBytes,
            connectedRepairLp, true,
        )

    fun withWorkScheduling(): AlnsWorkerConfig =
        AlnsWorkerConfig(
            profile, nodeBudget, numericalCompletion, toleranceCheck,
            true, sharingMemory, sharingMemoryWork, sharingMemoryScratch, sharingMemoryBytes,
            connectedRepairLp, numericalLp,
        )

    fun withSharingMemory(enabled: Boolean, work: Long, scratch: Int, bytes: Long? = null): AlnsWorkerConfig =
        AlnsWorkerConfig(
            profile, nodeBudget, numericalCompletion, toleranceCheck,
            workScheduled, enabled, work, scratch, bytes,
            connectedRepairLp, numericalLp,
        )

    fun withConnectedRepairLp(ceiling: LpConfig): AlnsWorkerConfig =
        AlnsWorkerConfig(
            profile, nodeBudget, numericalCompletion, toleranceCheck,
            workScheduled, sharingMemory, sharingMemoryWork, sharingMemoryScratch, sharingMemoryBytes,
            LpConfig.AUTO.cappedUnder(ceiling).takeIf { it.resolved(LpTechnique.BOUNDING) }, numericalLp,
        )

    override val label: String get() = "alns-${profile.label}"

    override fun materialize(
        problem: BakedProblem,
        index: Int,
        armId: Int,
        seed: Long,
        lsLambda: Double,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
        definitionalSweep: DefinitionalSweep?,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        pools: SharedPools?,
    ): PortfolioWorker {
        val floatLp = numericalLp || problem.semantics.relaxesFeasibility
        val residualCompletion = numericalCompletion || floatLp
        if (!residualCompletion && problem.numRealVars > 0) problem.fixedDiscreteSample()?.let { fixed ->
            return finiteExactNeighborhoodWorker(problem, fixed, objective, nodeBudget, true, seed + index, armId)
        }
        val evidenceModel = ModelIdentity.of(problem, objective)
        val matchedPools = pools?.takeIf { it.identity?.matches(evidenceModel) != false }
        val workerLabel = "alns/${profile.label}"
        val meter = SharingMeter()
        val alns = Alns(
            inner = LocalSearchSolver(
                problem,
                definitionalSweep = definitionalSweep,
                perMoveInvariants = definitionalSweep != null,
                completion = if (residualCompletion && problem.numRealVars > 0)
                    LeafRealCompletion(problem, objective, toleranceCheck, numericalLp = floatLp) else null,
            ).apply {
                matchedPools?.localSearchProjection?.let { engine.projection = it }
                matchedPools?.localSearchInvariants?.let { engine.invariantNetwork = it }
            },
            repairOperators = BacktrackRepair.Defaults,
            backtrack = BacktrackSolver(problem, LpSolveContext.finite(floatLp), matchedPools?.nativeProjection).apply {
                sharedPropagationIndexes = matchedPools?.propagationIndexes
            },
            backtrackParams = repairParams(seed + index, meter, toleranceCheck),
            minDestroyFraction = profile.minDestroyFraction,
            maxDestroyFraction = profile.maxDestroyFraction,
            pooledIncumbents = matchedPools?.solutions,
            acceptanceFor = acceptanceFactory(),
            literalSweep = definitionalSweep,
            connectedRepairLp = connectedRepairLp?.takeIf {
                objective != null && problem.numRealVars == 0 &&
                    DiffnOrderScope.hasMultipleVariableFactors(problem.factors)
            },
            rng = Random(seed + index),
        )
        return worker(alns, workerLabel, armId, seed + index, lsLambda, objective, lsObjective, onEvent)
            .bindEvidence(evidenceModel).also {
                it.nativeProjection = matchedPools?.nativeProjection
                it.sharedPropagationIndexes = matchedPools?.propagationIndexes
                it.sharingMeter = meter
            }
    }

    internal fun materializeWeighted(
        hard: BakedProblem,
        sourceObjective: WeightedClauseObjective,
        occurrences: WeightedClauseOccurrences,
        projection: LocalSearchPreparation,
        relaxation: WeightedClauseRelaxation,
        pools: SharedPools?,
        armId: Int,
        seed: Long,
        lsLambda: Double,
        onEvent: ((String, SearchEvent) -> Unit)?,
        cancellation: ExecutionControl,
    ): PortfolioWorker {
        val meter = SharingMeter()
        val workerLabel = "alns/${profile.label}"
        val local = LocalSearchSolver(hard).apply { engine.projection = projection }
        val repair = BacktrackSolver(relaxation.problem, LpSolveContext.finite(false), pools?.nativeProjection)
        val context = WeightedAlns(sourceObjective, occurrences, relaxation, local, repair, cancellation)
        val alns = Alns(
            inner = context.inner,
            destroyOperators = context.destroyOperators,
            repairOperators = BacktrackRepair.Defaults,
            backtrack = context.backtrack,
            backtrackParams = repairParams(seed, meter, toleranceCheck?.let { check ->
                { sample -> relaxation.sourceSample(sample, cancellation)?.let(check) == true }
            }),
            minDestroyFraction = profile.minDestroyFraction,
            maxDestroyFraction = profile.maxDestroyFraction,
            acceptanceFor = acceptanceFactory(),
            rng = Random(seed),
            weighted = context,
        ).also { it.incumbentToleranceCheck = toleranceCheck }
        return worker(alns, workerLabel, armId, seed, lsLambda, relaxation.objective, null, onEvent)
            .bindEvidence(ModelIdentity.of(sourceObjective.source), provesResults = false).also {
                it.nativeProjection = pools?.nativeProjection
                it.sharingMeter = meter
            }
    }

    private fun repairParams(seed: Long, meter: SharingMeter, tolerance: ((Sample) -> Boolean)?): BacktrackParams {
        // Fragment pins and incumbent bounds stay local to each repair.
        val clauses = SharedClausePool(measureMemory = sharingMemory,
            memorySampleWork = sharingMemoryWork, memorySampleScratchEntries = sharingMemoryScratch,
            softLimitBytes = sharingMemoryBytes)
        return BacktrackParams(
            randomSeed = seed,
            clauseExchange = PoolClauseExchange(
                clauses, skipPermanent = true, shareGlobalNogoods = false, meter = meter,
            ),
            nodeBudget = nodeBudget,
            toleranceCheck = tolerance,
        )
    }

    private fun worker(
        alns: Alns,
        workerLabel: String,
        armId: Int,
        seed: Long,
        lsLambda: Double,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
        onEvent: ((String, SearchEvent) -> Unit)?,
    ): PortfolioWorker {
        val params = LocalSearchParams(
            randomSeed = seed,
            costShaping = CostShaping.Linear(lambda = lsLambda),
            lsObjective = lsObjective,
            onEvent = onEvent?.let { sink -> { e -> sink(workerLabel, e) } },
            nodeBudget = nodeBudget,
        )
        return PortfolioWorker.of(
            workerLabel,
            armId,
            alns.session(),
            params,
            objective = objective,
            withWarmStart = { p, sample -> p.copy(initialAssignment = sample) },
            withInstructionBudget = { p, limit ->
                p.copy(maxInstructions = minOf(p.maxInstructions ?: Long.MAX_VALUE, limit))
            },
        ).also {
            it.family = ArmFamily.Lns
        }
    }

    // The start temperature makes a move saInitialWorsening worse than the first incumbent accept with ~50%
    // probability.
    private fun acceptanceFactory(): (Double) -> AcceptanceCriterion = if (profile.saInitialWorsening <= 0.0) {
        { AcceptanceCriterion.Improving }
    } else {
        { initialObjective ->
            val start = (profile.saInitialWorsening * abs(initialObjective) / ln(2.0)).coerceAtLeast(1.0)
            val schedule = Geometric(initialTemperature = start, coolingRate = profile.saCooling)
            AcceptanceCriterion.SimulatedAnnealing(schedule)
        }
    }

    companion object {
        val NEEDS: Set<ArmNeed> = setOf(ArmNeed.Objective)

        // Every slot is a fresh instance even when regimes repeat.
        fun diverse(count: Int, nodeBudget: NodeBudget? = null): List<AlnsWorkerConfig> =
            List(count) { AlnsWorkerConfig(AlnsProfile.Curated[it % AlnsProfile.Curated.size], nodeBudget) }
    }
}
