package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.objective.objectiveBoundOverlay
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.localsearch.CostShaping
import com.eignex.klause.localsearch.FunctionalObjective
import com.eignex.klause.localsearch.LeafRealCompletion
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchPreparation
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.localsearch.ObjectiveGuidance
import com.eignex.klause.localsearch.PreparedWeightedClauseObjective
import com.eignex.klause.localsearch.WeightedClauseOccurrences
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.stats.ProblemClass

// Materialises a `LocalSearchRecipe` into a `LocalSearchSession` worker. The recipe owns the search axes; this
// adapter owns only the run-time wiring (λ-shaping, warm-start, event sink, node budget).
internal data class LocalSearchWorkerConfig(
    val recipe: LocalSearchRecipe,
    val nodeBudget: NodeBudget? = null,
    private val reportResiduals: Boolean = false,
    private val reportPhaseTimes: Boolean = false,
    private val toleranceCheck: ((Sample) -> Boolean)? = null,
    private val numericalLp: Boolean = false,
    private val localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) : WorkerConfig {

    fun withToleranceCheck(check: (Sample) -> Boolean): LocalSearchWorkerConfig = copy(toleranceCheck = check)

    fun withLocalSearchTuning(tuning: LocalSearchTuning): LocalSearchWorkerConfig = copy(localSearchTuning = tuning)

    fun withLpEngineTuning(tuning: LpEngineTuning): LocalSearchWorkerConfig = copy(lpEngineTuning = tuning)

    override fun withNodeBudget(budget: NodeBudget): WorkerConfig = copy(nodeBudget = budget)

    override fun withNumericalLp(): LocalSearchWorkerConfig = copy(numericalLp = true)

    override val label: String get() = recipe.label
    private val workerLabel: String get() = "ls/$label"

    override fun withLsResiduals(): LocalSearchWorkerConfig = copy(reportResiduals = true)

    override fun withLsPhaseTimes(): LocalSearchWorkerConfig = copy(reportPhaseTimes = true)

    internal fun materializeWeighted(
        site: WorkerSite,
        objective: WeightedClauseObjective,
        occurrences: WeightedClauseOccurrences,
        projection: LocalSearchPreparation?,
        relaxation: WeightedClauseRelaxation?,
        identity: ModelIdentity,
    ): PortfolioWorker {
        val solver = LocalSearchSolver(
            site.problem, strategy = recipe.strategy, optimizeStrategy = recipe.optimizeStrategy,
            seedImplicitOnRestart = recipe.seedImplicitOnRestart,
        ).withTuning(localSearchTuning)
        if (projection != null && projection.matchesDomains(solver.engine.model.domains)) {
            solver.engine.projection = projection
        }
        val params = searchParams(site, site.pools).copy(objectiveGuidance = recipe.objectiveGuidance)
        val preparedObjective = PreparedWeightedClauseObjective(
            objective,
            occurrences,
            extendPooled = relaxation?.let { view -> { sample, cancel -> view.extend(sample, cancel) } },
            projectPooled = relaxation?.let { view ->
                { sample, cancel ->
                    when {
                        sample.numBoolVars == objective.source.numOriginalBoolVars -> sample
                        sample.numBoolVars >= view.problem.numBoolVars -> view.sourceSample(sample, cancel)
                        else -> null
                    }
                }
            },
        )
        return PortfolioWorker.ofWeightedMinimize(
            workerLabel,
            site.armId,
            resumable = { cancel, warm ->
                solver.engine.resumable(
                    preparedObjective,
                    params.copy(cancellation = cancel ?: params.cancellation, initialAssignment = warm),
                )
            },
            improvements = { warm, cancel, limit ->
                solver.engine.improvements(
                    preparedObjective,
                    params.copy(cancellation = cancel, initialAssignment = warm, maxInstructions = limit),
                )
            },
        ).bindEvidence(identity, provesResults = false)
    }

    override fun materialize(
        site: WorkerSite,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
    ): PortfolioWorker {
        val problem = site.problem
        val definitionalSweep = site.definitionalSweep
        val evidenceModel = ModelIdentity.of(problem, objective)
        val matchedPools = site.poolsFor(evidenceModel)
        // On a COP every arm optimizes: a violation-native recipe gets an `objective ≤ incumbent` ratchet overlaid
        // on its problem so it does not stop at feasibility.
        val (effectiveProblem, boundHandle) = if (objective != null &&
            recipe.feasibleDescent == FeasibleDescent.RatchetAsConstraint
        ) {
            objectiveBoundOverlay(problem, objective) ?: (problem to null)
        } else {
            problem to null
        }
        // WCNF indicators are private penalties; general defined outputs can also need hard-constraint repairs.
        val sweep = definitionalSweep ?: (lsObjective as? FunctionalObjective)?.booleanCostSweep?.takeIf {
            problem.numBoolVars <= WCNF_SWEEP_MAX_BOOLS && problem.numIntVars == 0 && problem.numRealVars == 0 &&
                problem.semantics.effective.format == SourceFormat.WCNF &&
                objective != null && recipe.perMoveInvariants &&
                recipe.objectiveGuidance == ObjectiveGuidance.Functional &&
                recipe.feasibleDescent == FeasibleDescent.SelfOwned
        }
        val completion = if (problem.numRealVars > 0) {
            LeafRealCompletion(
                problem, objective, toleranceCheck, numericalLp = numericalLp, lpEngineTuning = lpEngineTuning,
            )
        } else null
        val session = LocalSearchSolver(
            effectiveProblem,
            strategy = recipe.strategy,
            optimizeStrategy = recipe.optimizeStrategy,
            definitionalSweep = sweep,
            perMoveInvariants = sweep != null && recipe.perMoveInvariants,
            seedImplicitOnRestart = recipe.seedImplicitOnRestart,
            // Floating scores guide candidates; the residual LP retains the configured source guarantee.
            completion = completion,
        ).withTuning(localSearchTuning).apply {
            objectiveBound = boundHandle
            engine.sharedRootLpPoint = matchedPools?.rootLpPoint
            val sharedProjection = matchedPools?.localSearchProjection
            if (effectiveProblem === problem) {
                sharedProjection?.takeIf { it.matchesDomains(engine.model.domains) }?.let { engine.projection = it }
                if (sweep === definitionalSweep) {
                    matchedPools?.localSearchInvariants?.let { engine.invariantNetwork = it }
                }
            } else {
                sharedProjection?.withObjectiveBound(problem, engine.model)?.let { engine.projection = it }
            }
        }.session()
        val params = searchParams(site, matchedPools)
            .copy(lsObjective = lsObjective, objectiveGuidance = recipe.objectiveGuidance)
        return localSearchWorker(workerLabel, site.armId, session, params, objective)
            .alsoClose(completion)
            .bindEvidence(evidenceModel)
    }

    // No completion is supplied for real columns: the engine then builds the one that keeps the values the score
    // graded, where a leaf completion would replace them. The model's own tolerances accept its points, so a wider
    // tolerance check has no part.
    override fun materializeScored(site: WorkerSite, scorer: ObjectiveScorer): PortfolioWorker {
        val problem = site.problem
        val pools = site.pools
        val definitionalSweep = site.definitionalSweep
        if (recipe.feasibleDescent == FeasibleDescent.RatchetAsConstraint) rejectScore()
        val solver = LocalSearchSolver(
            problem,
            strategy = recipe.strategy,
            optimizeStrategy = recipe.optimizeStrategy,
            definitionalSweep = definitionalSweep,
            perMoveInvariants = definitionalSweep != null && recipe.perMoveInvariants,
            seedImplicitOnRestart = recipe.seedImplicitOnRestart,
        ).withTuning(localSearchTuning)
        pools?.localSearchProjection?.takeIf { it.matchesDomains(solver.engine.model.domains) }?.let {
            solver.engine.projection = it
        }
        pools?.localSearchInvariants?.let { solver.engine.invariantNetwork = it }
        return localSearchWorker(workerLabel, site.armId, solver.session(), searchParams(site, pools), scorer)
            .bindEvidence(ModelIdentity.of(problem, scorer.objective))
    }

    // Local search neither learns nor consumes clauses or cuts, so the solutions are all it reads from the pools.
    private fun searchParams(site: WorkerSite, pools: SharedPools?) = LocalSearchParams(
        randomSeed = site.seed + site.index,
        costShaping = CostShaping.Linear(lambda = site.lsLambda),
        onEvent = site.eventsFrom(workerLabel),
        // Keeps a single over-populated constraint kind from steering the initial descent.
        normalizeWeightsByClass = true,
        reportResiduals = reportResiduals,
        reportPhaseTimes = reportPhaseTimes,
        pooledIncumbents = pools?.solutions,
        nodeBudget = nodeBudget,
    )

    companion object {
        fun byLabel(label: String): LocalSearchWorkerConfig = LocalSearchWorkerConfig(LocalSearchCatalog.byLabel(label))

        fun diverse(
            kind: Kind,
            count: Int,
            nodeBudget: NodeBudget? = null,
            problemClass: ProblemClass = ProblemClass.FiniteCp,
        ): List<LocalSearchWorkerConfig> =
            LocalSearchCatalog.diverse(kind, count, problemClass).map { LocalSearchWorkerConfig(it, nodeBudget) }
    }
}
