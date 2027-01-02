package com.eignex.klause.portfolio

import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.localsearch.CostShaping
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchPreparation
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.localsearch.WeightedClauseOccurrences
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.meta.alns.Alns
import com.eignex.klause.meta.alns.BacktrackRepair
import com.eignex.klause.meta.alns.DestroyOperator
import com.eignex.klause.meta.alns.DiffnOrderScope
import com.eignex.klause.meta.alns.ScoredAlns
import com.eignex.klause.meta.alns.WeightedAlns
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.presolve.PresolveClauseEliminator
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.theory.completion.DefaultContinuousLocalSupport
import com.eignex.klause.theory.completion.LeafRealCompletion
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
    ): PortfolioWorker = buildWorker(site, objective, lsObjective, null)

    override fun materializeScored(site: WorkerSite, scorer: ObjectiveScorer): PortfolioWorker =
        buildWorker(site, null, null, scorer)

    private fun buildWorker(
        site: WorkerSite,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
        scorer: ObjectiveScorer?,
    ): PortfolioWorker {
        val problem = site.problem
        val sweep = site.definitionalSweep
        val seed = site.seed + site.index
        val evidenceModel = ModelIdentity.of(problem, scorer?.objective ?: objective)
        val pools = if (scorer == null) site.poolsFor(evidenceModel) else site.pools
        // Scored searches keep the real values they graded and learn clauses conditioned on their incumbent.
        val meter = if (scorer == null) SharingMeter() else null
        val completion = if (scorer == null && problem.numRealVars > 0) {
            LeafRealCompletion(
                problem, objective, toleranceCheck, numericalLp, lpTuning.engine,
                realArithmetic = site.realArithmetic,
            )
        } else null
        val local = LocalSearchSolver(
            problem, definitionalSweep = sweep, perMoveInvariants = sweep != null, completion = completion,
        ).withTuning(localSearchTuning)
            .withContinuousSupport(DefaultContinuousLocalSupport(site.realArithmetic)).apply {
                if (scorer == null) engine.sharedRootLpPoint = pools?.rootLpPoint
                reuse(pools?.localSearchProjection, pools?.localSearchInvariants)
            }
        val scored = scorer?.let { ScoredAlns(it, problem, sweep) }
        val alns = Alns(
            inner = local,
            destroyOperators = scored?.destroyOperators ?: buildList {
                addAll(DestroyOperator.Defaults)
                add(DestroyOperator.ObjectiveCluster)
                pools?.rootLpPoint?.let { add(DestroyOperator.rins(it)) }
            },
            repairOperators = BacktrackRepair.Defaults,
            backtrack = repairSolver(problem, pools, site.realArithmetic),
            backtrackParams = if (meter == null) {
                BacktrackParams(randomSeed = seed, nodeBudget = nodeBudget, toleranceCheck = toleranceCheck)
            } else {
                repairParams(seed, meter, toleranceCheck, pools, site.index, mipRepairLp(problem, objective))
            },
            minDestroyFraction = profile.minDestroyFraction,
            maxDestroyFraction = profile.maxDestroyFraction,
            pooledIncumbents = pools?.solutions,
            literalSweep = sweep,
            scored = scored,
            connectedRepairRelaxation = connectedRepairLp?.takeIf {
                objective != null && problem.numRealVars == 0 &&
                    DiffnOrderScope.hasMultipleVariableFactors(problem.factors)
            }?.let { LpBacktrackConfig(lpConfig = it) },
            rng = Random(seed),
            realArithmetic = site.realArithmetic,
        )
        return worker(alns, site, scorer ?: objective, lsObjective)
            .alsoClose(completion)
            .bindEvidence(evidenceModel).also {
                it.nativeProjection = pools?.nativeProjection
                it.sharedPropagationIndexes = pools?.propagationIndexes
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
        val local = LocalSearchSolver(site.problem).withTuning(localSearchTuning).apply { reuse(projection) }
        val repair = BacktrackSolver.withLp(
            relaxation.problem,
            LpSolveContext.finite(false, tuning = lpTuning.engine),
            pools?.nativeProjection,
            backtrackTuning,
            lpTuning,
            clauseEliminator = PresolveClauseEliminator,
            realArithmetic = site.realArithmetic,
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
            realArithmetic = site.realArithmetic,
        ).also { it.incumbentToleranceCheck = toleranceCheck }
        return worker(alns, site, relaxation.objective, null)
            .bindEvidence(ModelIdentity.of(sourceObjective.source), provesResults = false).also {
                it.nativeProjection = pools?.nativeProjection
                it.sharingMeter = meter
            }
    }

    private fun searchParams(site: WorkerSite, lsObjective: IncrementalObjective?) = LocalSearchParams(
        randomSeed = site.seed + site.index,
        costShaping = CostShaping.Linear(),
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

    private fun repairSolver(
        problem: BakedProblem,
        pools: SharedPools?,
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
    ): BacktrackSolver = BacktrackSolver.withLp(
        problem,
        LpSolveContext.forProblem(problem, numericalLp, tuning = lpTuning.engine),
        pools?.nativeProjection,
        backtrackTuning,
        lpTuning,
        clauseEliminator = PresolveClauseEliminator,
        realArithmetic = realArithmetic,
    ).apply {
        sharedPropagationIndexes = pools?.propagationIndexes
    }

    private fun repairParams(
        seed: Long,
        meter: SharingMeter,
        tolerance: ((Sample) -> Boolean)?,
        pools: SharedPools? = null,
        origin: Int = SharedClausePool.NO_ORIGIN,
        lpConfig: LpConfig? = null,
    ): BacktrackParams {
        // Fragment pins and incumbent bounds stay local to each repair; a matched portfolio pool supplies a bounded
        // set of peer unit clauses while conditioned sharing withholds permanent assertions and Farkas nogoods.
        val exchange = pools?.clauses?.let {
            PoolClauseExchange(
                it,
                origin = origin,
                tally = pools.contributions,
                meter = meter,
                conditioned = true,
                unitsOnly = true,
                maxSessionImports = ALNS_REPAIR_MAX_IMPORT_CLAUSES,
            )
        }
        return BacktrackParams(
            randomSeed = seed,
            clauseExchange = exchange,
            nodeBudget = nodeBudget,
            toleranceCheck = tolerance,
        ).withLp(lpConfig = lpConfig)
    }

    private fun worker(
        alns: Alns,
        site: WorkerSite,
        objective: Objective?,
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
