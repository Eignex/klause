package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.localsearch.CostShaping
import com.eignex.klause.localsearch.LeafRealCompletion
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchPreparation
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.localsearch.WeightedClauseOccurrences
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.meta.alns.Alns
import com.eignex.klause.meta.alns.BacktrackRepair
import com.eignex.klause.meta.alns.DestroyOperator
import com.eignex.klause.meta.alns.DiffnOrderScope
import com.eignex.klause.meta.alns.ScoredAlns
import com.eignex.klause.meta.alns.WeightedAlns
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random

// Hybrid ALNS arm: each destroyed neighbourhood is repaired by a bounded backtrack LCG+LP solve under the
// pinned complement. Anytime only, it never claims completeness; on a CSP Alns degrades to its inner LS.
//
// nodeBudget must be passed explicitly because this arm builds its repair BacktrackParams itself; without it
// the bootstrap and repair searches neither count against the node cap nor stop at it. Each outer iteration
// also charges its flip allowance as LS moves, so a run whose repairs never search still stops at the cap.
internal data class AlnsWorkerConfig(
    val profile: AlnsProfile = AlnsProfile.Default,
    val nodeBudget: NodeBudget? = null,
    private val toleranceCheck: ((Sample) -> Boolean)? = null,
    private val connectedRepairLp: LpConfig? = null,
    private val repairLpCeiling: LpConfig = LpConfig.AUTO,
    private val numericalLp: Boolean = false,
    private val localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    private val backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
) : WorkerConfig {

    fun withToleranceCheck(check: (Sample) -> Boolean): AlnsWorkerConfig = copy(toleranceCheck = check)

    fun withLocalSearchTuning(tuning: LocalSearchTuning): AlnsWorkerConfig = copy(localSearchTuning = tuning)

    fun withBacktrackTuning(tuning: BacktrackTuning): AlnsWorkerConfig = copy(backtrackTuning = tuning)

    fun withLpTuning(tuning: LpTuning): AlnsWorkerConfig = copy(lpTuning = tuning)

    override fun withNodeBudget(budget: NodeBudget): WorkerConfig = copy(nodeBudget = budget)

    override fun withNumericalLp(): AlnsWorkerConfig = copy(numericalLp = true)

    fun withConnectedRepairLp(ceiling: LpConfig): AlnsWorkerConfig = copy(
        connectedRepairLp = LpConfig.AUTO.cappedUnder(ceiling).takeIf { it.resolved(LpTechnique.BOUNDING) },
        repairLpCeiling = ceiling,
    )

    override val label: String get() = "alns-${profile.label}"
    private val workerLabel: String get() = "alns/${profile.label}"

    override fun materialize(
        site: WorkerSite,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
    ): PortfolioWorker {
        val problem = site.problem
        val definitionalSweep = site.definitionalSweep
        val seed = site.seed + site.index
        val evidenceModel = ModelIdentity.of(problem, objective)
        val matchedPools = site.poolsFor(evidenceModel)
        val meter = SharingMeter()
        val completion = if (problem.numRealVars > 0) {
            LeafRealCompletion(
                problem, objective, toleranceCheck, numericalLp = numericalLp, lpEngineTuning = lpTuning.engine,
            )
        } else null
        val destroyOperators = buildList {
            addAll(DestroyOperator.Defaults)
            add(DestroyOperator.ObjectiveCluster)
            matchedPools?.rootLpPoint?.let { add(DestroyOperator.rins(it)) }
        }
        val alns = Alns(
            inner = LocalSearchSolver(
                problem,
                definitionalSweep = definitionalSweep,
                perMoveInvariants = definitionalSweep != null,
                completion = completion,
            ).withTuning(localSearchTuning).apply {
                engine.sharedRootLpPoint = matchedPools?.rootLpPoint
                matchedPools?.localSearchProjection?.takeIf { it.matchesDomains(engine.model.domains) }?.let {
                    engine.projection = it
                }
                matchedPools?.localSearchInvariants?.let { engine.invariantNetwork = it }
            },
            destroyOperators = destroyOperators,
            repairOperators = BacktrackRepair.Defaults,
            backtrack = BacktrackSolver(
                problem,
                LpSolveContext.forProblem(problem, numericalLp, tuning = lpTuning.engine),
                matchedPools?.nativeProjection,
                backtrackTuning,
                lpTuning,
            ).apply {
                sharedPropagationIndexes = matchedPools?.propagationIndexes
            },
            backtrackParams = repairParams(
                seed,
                meter,
                toleranceCheck,
                clauses = matchedPools?.clauses,
                origin = site.index,
                tally = matchedPools?.contributions,
                lpConfig = mipRepairLp(problem, objective),
            ),
            minDestroyFraction = profile.minDestroyFraction,
            maxDestroyFraction = profile.maxDestroyFraction,
            pooledIncumbents = matchedPools?.solutions,
            literalSweep = definitionalSweep,
            connectedRepairLp = connectedRepairLp?.takeIf {
                objective != null && problem.numRealVars == 0 &&
                    DiffnOrderScope.hasMultipleVariableFactors(problem.factors)
            },
            rng = Random(seed),
        )
        return worker(alns, site, objective, lsObjective)
            .alsoClose(completion)
            .bindEvidence(evidenceModel).also {
                it.nativeProjection = matchedPools?.nativeProjection
                it.sharedPropagationIndexes = matchedPools?.propagationIndexes
                it.sharingMeter = meter
            }
    }

    internal fun materializeWeighted(
        site: WorkerSite,
        sourceObjective: WeightedClauseObjective,
        occurrences: WeightedClauseOccurrences,
        projection: LocalSearchPreparation,
        relaxation: WeightedClauseRelaxation,
        cancellation: ExecutionControl,
    ): PortfolioWorker {
        val pools = site.pools
        val seed = site.seed + site.index
        val meter = SharingMeter()
        val local = LocalSearchSolver(site.problem).withTuning(localSearchTuning).apply {
            if (projection.matchesDomains(engine.model.domains)) engine.projection = projection
        }
        val repair = BacktrackSolver(
            relaxation.problem,
            LpSolveContext.finite(false, tuning = lpTuning.engine),
            pools?.nativeProjection,
            backtrackTuning,
            lpTuning,
        )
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
            pooledIncumbents = pools?.solutions,
            rng = Random(seed),
            weighted = context,
        ).also { it.incumbentToleranceCheck = toleranceCheck }
        return worker(alns, site, relaxation.objective, null)
            .bindEvidence(ModelIdentity.of(sourceObjective.source), provesResults = false).also {
                it.nativeProjection = pools?.nativeProjection
                it.sharingMeter = meter
            }
    }

    // Repairs exchange no clauses, since every one a scored search learns rests on its incumbent. Real columns keep the
    // engines' own completions, as in the scored local-search arm.
    override fun materializeScored(site: WorkerSite, scorer: ObjectiveScorer): PortfolioWorker {
        val problem = site.problem
        val pools = site.pools
        val definitionalSweep = site.definitionalSweep
        val seed = site.seed + site.index
        val local = LocalSearchSolver(
            problem,
            definitionalSweep = definitionalSweep,
            perMoveInvariants = definitionalSweep != null,
        ).withTuning(localSearchTuning).apply {
            pools?.localSearchProjection?.takeIf { it.matchesDomains(engine.model.domains) }?.let {
                engine.projection = it
            }
            pools?.localSearchInvariants?.let { engine.invariantNetwork = it }
        }
        val repair = BacktrackSolver(
            problem,
            LpSolveContext.forProblem(problem, numericalLp, tuning = lpTuning.engine),
            pools?.nativeProjection,
            backtrackTuning,
            lpTuning,
        ).apply {
            sharedPropagationIndexes = pools?.propagationIndexes
        }
        val scored = ScoredAlns(scorer, problem, definitionalSweep)
        val alns = Alns(
            inner = local,
            destroyOperators = scored.destroyOperators,
            repairOperators = BacktrackRepair.Defaults,
            backtrack = repair,
            backtrackParams = BacktrackParams(
                randomSeed = seed, nodeBudget = nodeBudget, toleranceCheck = toleranceCheck,
            ),
            minDestroyFraction = profile.minDestroyFraction,
            maxDestroyFraction = profile.maxDestroyFraction,
            pooledIncumbents = pools?.solutions,
            literalSweep = definitionalSweep,
            rng = Random(seed),
            scored = scored,
        )
        return localSearchWorker(
            workerLabel,
            site.armId,
            alns.session(),
            searchParams(site, null),
            scorer,
        ).bindEvidence(ModelIdentity.of(problem, scorer.objective)).also {
            it.family = ArmFamily.Lns
            it.nativeProjection = pools?.nativeProjection
            it.sharedPropagationIndexes = pools?.propagationIndexes
        }
    }

    private fun searchParams(site: WorkerSite, lsObjective: IncrementalObjective?) = LocalSearchParams(
        randomSeed = site.seed + site.index,
        costShaping = CostShaping.Linear(lambda = site.lsLambda),
        lsObjective = lsObjective,
        onEvent = site.eventsFrom(workerLabel),
        nodeBudget = nodeBudget,
    )

    private fun mipRepairLp(problem: BakedProblem, objective: LinearObjective?): LpConfig? {
        if (objective == null) return null
        if (problem.numRealVars == 0 && !isLinearMip(problem)) return null
        return LpConfig.AUTO.cappedUnder(repairLpCeiling).takeIf { it.resolved(LpTechnique.BOUNDING) }
    }

    private fun isLinearMip(problem: BakedProblem): Boolean {
        var hasLinear = false
        for (factor in problem.factors) {
            when (factor) {
                is Linear, is PseudoBoolean -> hasLinear = true
                is Clause -> Unit
                else -> return false
            }
        }
        return hasLinear
    }

    private fun repairParams(
        seed: Long,
        meter: SharingMeter,
        tolerance: ((Sample) -> Boolean)?,
        clauses: SharedClausePool? = null,
        origin: Int = SharedClausePool.NO_ORIGIN,
        tally: ContributionTally? = null,
        lpConfig: LpConfig? = null,
    ): BacktrackParams {
        // Fragment pins and incumbent bounds stay local to each repair; a matched portfolio pool supplies
        // inbound peer clauses while conditioned sharing withholds permanent assertions and Farkas nogoods.
        val exchange = PoolClauseExchange(
            clauses ?: SharedClausePool(), origin = origin, tally = tally, meter = meter,
        ).conditioned()
        return BacktrackParams(
            randomSeed = seed,
            clauseExchange = exchange,
            nodeBudget = nodeBudget,
            toleranceCheck = tolerance,
            lpConfig = lpConfig,
        )
    }

    private fun worker(
        alns: Alns,
        site: WorkerSite,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
    ): PortfolioWorker = localSearchWorker(
        workerLabel,
        site.armId,
        alns.session(),
        searchParams(site, lsObjective),
        objective,
    ).also {
        it.family = ArmFamily.Lns
    }

    companion object {
        val NEEDS: Set<ArmNeed> = setOf(ArmNeed.Objective)

        // Every slot is a fresh instance even when regimes repeat.
        fun diverse(count: Int, nodeBudget: NodeBudget? = null): List<AlnsWorkerConfig> =
            List(count) { AlnsWorkerConfig(AlnsProfile.Curated[it % AlnsProfile.Curated.size], nodeBudget) }
    }
}
