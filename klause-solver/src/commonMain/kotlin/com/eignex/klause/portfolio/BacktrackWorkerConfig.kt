package com.eignex.klause.portfolio

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEffort
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.bounding.hasDefaultNumericalSettings
import com.eignex.klause.lp.bounding.lpConfig
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.presolve.PresolveClauseEliminator
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.statesRealChoices

// The recipe owns the search config; this adapter owns only the run-time wiring (shared pools, bound
// pruning, event sink).
internal data class BacktrackWorkerConfig(
    val recipe: BacktrackRecipe,
    private val toleranceCheck: ((Sample) -> Boolean)? = null,
    private val coreRefinement: CoreRefinementMode = CoreRefinementMode.AUTO,
    private val numericalLp: Boolean = false,
    private val optimalityGap: OptimalityGap? = null,
    private val backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
) : WorkerConfig {

    val arm: BacktrackArm? get() = recipe.arm
    override val label: String get() = recipe.label

    override fun materialize(
        site: WorkerSite,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
    ): PortfolioWorker {
        val problem = site.problem
        val index = site.index
        val evidenceModel = ModelIdentity.of(problem, objective)
        lateinit var worker: PortfolioWorker
        val matchedPools = site.poolsFor(evidenceModel)
        val workerLabel = "bt/$label"
        var params = recipe.build(site.seed + 1000L + index, site.eventsFrom(workerLabel))
        // The gap is in the portfolio's objective units, which only a worker on the pooled model shares.
        params = params.copy(toleranceCheck = toleranceCheck,
            optimalityGap = optimalityGap?.takeIf { objective != null && matchedPools?.identity != null })
        if (recipe.arm == BacktrackArm.CoreGuided) {
            val coreParams = params
            val core = CoreGuidedWorkerConfig(
                params.nodeBudget,
                coreRefinement = coreRefinement,
                numericalLp = numericalLp,
                backtrackTuning = backtrackTuning,
                lpTuning = lpTuning,
            ) { coreParams }
            return core.materialize(site, objective, lsObjective).also { it.backtrackArm = recipe.arm }
        }
        // Shared entries name the worker's position as their origin, so replicas of one arm are credited apart.
        val meter = SharingMeter()
        matchedPools?.clauses?.let {
            params = params.copy(
                clauseExchange = PoolClauseExchange(
                    it, origin = index, tally = matchedPools.contributions, meter = meter,
                ),
            )
        }
        matchedPools?.cuts?.let {
            params = params.withLp(
                cutExchange = PoolCutExchange(it, origin = index, tally = matchedPools.contributions, meter = meter),
            )
        }
        if (objective != null) {
            matchedPools?.bounds?.let { bounds ->
                params = params.copy(
                    objectiveLowerBoundSink = { v ->
                        meter.exported(SharingChannel.Floor, 1)
                        val invocation = worker.evidenceInvocation?.takeIf { worker.sharingInvocation != null }
                        val raise = if (invocation != null) {
                            if (v.isFinite()) bounds.publish(CompletedEnginePublication.ObjectiveBound(invocation, v))
                            else 0.0
                        } else 0.0
                        matchedPools.contributions.note(Contribution.Floor, index, raise)
                    },
                    objectiveLowerBoundSupplier = {
                        bounds.current().also { meter.observed(SharingChannel.Floor, it.toBits()) }
                    },
                    sharingTimer = meter::charge,
                )
            }
            matchedPools?.varBounds?.let { vb ->
                params = params.copy(
                    globalVarBoundSink = { v, lo, hi ->
                        meter.exported(SharingChannel.Bounds, 1)
                        val invocation = worker.evidenceInvocation?.takeIf { worker.sharingInvocation != null }
                        if (invocation != null) vb.publish(
                            CompletedEnginePublication.IntegerWindow(invocation, v, lo, hi), origin = index)
                    },
                    globalVarLowerSupplier = vb::lowerOf,
                    globalVarUpperSupplier = vb::upperOf,
                    globalVarImportSink = { v, lower ->
                        meter.imported(SharingChannel.Bounds, 1)
                        val from = if (lower) vb.lowerOriginOf(v) else vb.upperOriginOf(v)
                        if (from != index) matchedPools.contributions.note(Contribution.Bound, from)
                    },
                )
            }
            matchedPools?.solutions?.let {
                params = params.copy(
                    improvedSolutionSink = incumbentSink(matchedPools, evidenceModel, meter, params.cancellation) {
                        worker
                    },
                )
            }
            // One exchange supplies the version sequence used by this worker's subscription.
            matchedPools?.solutions?.let { source ->
                params = params.copy(pooledIncumbents = source.metered(meter), solutionPhasing = true)
            }
        }
        // The arm searches as an LP-guided tree where the node LPs represent the whole model: every node solves its LP
        // without an allowance, and no restart discards the open nodes that carry the floor.
        val treeLpConfig = params.lpConfig
        val lpTree = treeLpConfig != null &&
            treeLpConfig.resolved(LpTechnique.BOUNDING) &&
            params.componentFactory == null &&
            !problem.requiresRealCompletionSearch() &&
            !problem.statesRealChoices() &&
            isLinearBnbModel(problem) &&
            (recipe.arm == BacktrackArm.LpDefault || recipe.arm == BacktrackArm.LpAggressive) &&
            LpAutoConfig.resolve(problem, treeLpConfig, params.lpPlan, objective, lpTuning).bounding
        if (lpTree) {
            params = params.withLp(lpPlan = params.lpPlan.copy(boundMaxOpsPerNode = 0L, lpWorkBudgetFraction = 0.0))
                .copy(emaRestart = false, adaptiveRestart = false, lubyRestartBase = null)
        }
        val searchTuning = if (lpTree) {
            lpTuning.copy(bounding = lpTuning.bounding.copy(
                ladderFloor = LpEffort.BOUND,
                // An LP stopped early leaves its node without a bound or a branching point.
                minNodeWorkOps = lpTuning.bounding.maxNodeWorkOps,
            ))
        } else {
            lpTuning
        }
        worker = sessionWorker(site, workerLabel, matchedPools, params, objective, searchTuning)
        worker.lpTree = lpTree
        worker.sharing = sharingOf(matchedPools, objective, params)
        return worker.bind(evidenceModel, matchedPools, meter, params, objective != null)
    }

    // Peers exchange incumbents alone: every clause, floor and bound a scored search derives rests on its incumbent,
    // and the relaxation has no objective row to cut or bound.
    override fun materializeScored(site: WorkerSite, scorer: ObjectiveScorer): PortfolioWorker {
        val problem = site.problem
        val pools = site.pools
        val workerLabel = "bt/$label"
        val built = recipe.build(site.seed + 1000L + site.index, site.eventsFrom(workerLabel))
        if (recipe.arm == BacktrackArm.CoreGuided || built.objectiveGuidedValues) {
            rejectScore()
        }
        val identity = ModelIdentity.of(problem, scorer.objective)
        val meter = SharingMeter()
        lateinit var worker: PortfolioWorker
        var params = built.copy(toleranceCheck = toleranceCheck, optimalityGap = optimalityGap)
        pools?.solutions?.let { exchange ->
            params = params.copy(
                improvedSolutionSink = incumbentSink(pools, identity, meter, params.cancellation) { worker },
                pooledIncumbents = exchange.metered(meter),
                solutionPhasing = true,
            )
        }
        worker = sessionWorker(site, workerLabel, pools, params, scorer)
        return worker.bind(identity, pools, meter, params, optimizing = true)
    }

    private fun sessionWorker(
        site: WorkerSite,
        workerLabel: String,
        pools: SharedPools?,
        params: BacktrackParams,
        objective: Objective?,
        searchTuning: LpTuning = lpTuning,
    ): PortfolioWorker {
        val context = LpSolveContext.forProblem(site.problem, numericalLp, tuning = lpTuning.engine)
        val solver = BacktrackSolver.withLp(
            site.problem, context, pools?.nativeProjection, backtrackTuning, searchTuning,
            clauseEliminator = PresolveClauseEliminator,
            realArithmetic = ::TranscendentalArithmetic,
        )
        solver.sharedPropagationIndexes = pools?.propagationIndexes
        val scored = objective is ObjectiveScorer
        if (!scored) solver.sharedRootLpPoint = pools?.rootLpPoint
        return PortfolioWorker.of(
            workerLabel, site.armId, StatelessSession(solver), params, objective,
            withSharedIncumbents = if (objective != null) { p, shared -> p.copy(sharedIncumbents = shared) } else null,
            withBound = if (objective != null) { p, read -> p.copy(objectiveBoundSupplier = read) } else null,
        ).also {
            // A scored proof needs uninterrupted opening and retained coverage even when its search restarts.
            it.atomicOptimizationOpening = objective != null && (scored || solver.hasAtomicOptimizationOpening(params))
            it.restartingSearch = !scored &&
                (params.emaRestart || params.adaptiveRestart || params.lubyRestartBase != null)
        }
    }

    private fun PortfolioWorker.bind(
        model: ModelIdentity,
        pools: SharedPools?,
        meter: SharingMeter,
        params: BacktrackParams,
        optimizing: Boolean,
    ): PortfolioWorker = bindEvidence(model).also {
        it.controlsObjectiveCutoff = optimizing
        it.sharedPools = pools
        it.nativeProjection = pools?.nativeProjection
        it.sharedPropagationIndexes = pools?.propagationIndexes
        it.sharingMeter = meter
        it.optimalityGap = params.optimalityGap
        it.backtrackArm = recipe.arm
    }

    companion object {
        fun byLabel(label: String): BacktrackWorkerConfig = BacktrackWorkerConfig(BacktrackCatalog.byLabel(label))

        // The seed and event sink are overridden per slot, so one template is safe to reuse.
        fun ofParams(label: String, template: BacktrackParams): BacktrackRecipe =
            BacktrackRecipe(label) { seed, onEvent -> template.copy(randomSeed = seed, onEvent = onEvent) }

        // Wraps past the pool size, so larger pools repeat the strong arms on fresh seeds.
        fun diverse(
            kind: Kind,
            count: Int,
            lpCeiling: LpConfig = LpConfig.AGGRESSIVE,
            nodeBudget: NodeBudget? = null,
            facts: ProblemFacts = ProblemFacts.assumed(kind),
            edit: ((BacktrackParams) -> BacktrackParams)? = null,
        ): List<BacktrackWorkerConfig> {
            require(count >= 1) { "count must be ≥ 1" }
            val order = BacktrackCatalog.ranked(kind, facts)
            return List(count) {
                BacktrackWorkerConfig(
                    order[it % order.size].editing(edit).capLp(lpCeiling).spending(nodeBudget),
                )
            }
        }
    }
}

// Linear and Boolean-linear models (with or without symmetry breaking) are represented by the node LPs once
// conditional rows bind and disequalities split, while `PropagationSession` enforces symmetry handling and
// forwards orbital fixings to the node LP.
internal fun isLinearBnbModel(problem: Problem): Boolean =
    (problem.factors.isEmpty() || problem.factors.any { it !is SymmetryHandling }) && problem.factors.all { factor ->
        when (factor) {
            is Linear -> factor.realVars.isEmpty() || factor.hasClosedRows
            is SymmetryHandling -> true
            else -> factor.linearForm is LinearForm.Conjunction
        }
    }

// A strict row, a disequality or an equivalence over a real has an open side, whose optimum the node LP cannot attain.
private val Linear.hasClosedRows: Boolean
    get() = !isEquivalent && (guardedForm ?: linearForm)?.rows.orEmpty().none {
        it.strict || it.relation == LinearOp.NE
    }

// Whether this arm runs a cut separator, the only source of cuts it publishes: the plan's own cut or circuit
// rounds, or a config whose emphasis and overrides admit them for the relaxation to switch on.
private fun BacktrackParams.separatesCuts(): Boolean {
    val config = lpConfig
    return lpPlan.cuts || lpPlan.circuit ||
        (config != null && (config.resolved(LpTechnique.CUTS) || config.resolved(LpTechnique.CIRCUIT)))
}

// What a complete arm contributes through `pools`. A core-guided arm passes no `params`: it exchanges neither cuts
// nor variable bounds.
internal fun sharingOf(
    pools: SharedPools?,
    objective: LinearObjective?,
    params: BacktrackParams?,
): Set<Contribution> = buildSet {
    if (pools?.clauses != null) add(Contribution.Clause)
    if (pools?.cuts != null && params?.separatesCuts() == true) add(Contribution.Cut)
    if (pools?.bounds != null && objective != null) add(Contribution.Floor)
    if (pools?.varBounds != null && objective != null && params != null) add(Contribution.Bound)
}

// Applied per worker so selector state stays unshared.
internal fun BacktrackRecipe.editing(edit: ((BacktrackParams) -> BacktrackParams)?): BacktrackRecipe =
    if (edit == null) this else BacktrackRecipe(origin, label) { seed, onEvent -> edit(build(seed, onEvent)) }

// Caps each LP arm under the `--lp` ceiling so no arm runs LP above what the user permitted, and the
// ceiling's per-technique overrides toggle techniques across the pool. Non-LP arms keep no LP, though an
// explicit preparation policy still reaches their raw LP plans.
internal fun BacktrackRecipe.capLp(ceiling: LpConfig): BacktrackRecipe =
    BacktrackRecipe(origin, label) { seed, onEvent ->
        val p = build(seed, onEvent)
        val intended = p.lpConfig
        val prep = ceiling.sourcePreparation
        if (intended != null) p.withLp(lpConfig = intended.cappedUnder(ceiling))
        else if (prep == null || p.lpPlan.hasDefaultNumericalSettings()) p
        else p.withLp(lpPlan = p.lpPlan.copy(sourcePreparation = prep))
    }

internal fun BacktrackRecipe.spending(budget: NodeBudget?): BacktrackRecipe {
    if (budget == null) return this
    return BacktrackRecipe(origin, label) { seed, onEvent -> build(seed, onEvent).copy(nodeBudget = budget) }
}
