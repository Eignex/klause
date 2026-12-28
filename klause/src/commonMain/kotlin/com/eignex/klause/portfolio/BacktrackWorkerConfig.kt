package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PooledGuidanceKind
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.backtrack.PooledGuidanceObserver
import com.eignex.klause.backtrack.TunableVariableSelector
import com.eignex.klause.backtrack.freshWithTuning
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.bnb.BnbBranchingMode
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbSolve
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.FiniteBnbSearch
import com.eignex.klause.bnb.bnbBoundPruningTolerance
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.bounding.LpRootPointObserver
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.bounding.hasDefaultNumericalSettings
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl

// The recipe owns the search config; this adapter owns only the run-time wiring (shared pools, bound
// pruning, event sink).
internal data class BacktrackWorkerConfig(
    val recipe: BacktrackRecipe,
    private val toleranceCheck: ((Sample) -> Boolean)? = null,
    private val coreRefinement: CoreRefinementMode = CoreRefinementMode.AUTO,
    private val onLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
    private val onGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
    private val numericalLp: Boolean = false,
    private val optimalityGap: OptimalityGap? = null,
    private val onRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
) : WorkerConfig {

    fun withToleranceCheck(check: (Sample) -> Boolean): BacktrackWorkerConfig = copy(toleranceCheck = check)

    override fun withNumericalLp(): BacktrackWorkerConfig = copy(numericalLp = true)

    fun withOptimalityGap(gap: OptimalityGap): BacktrackWorkerConfig = copy(optimalityGap = gap)

    override fun withNodeBudget(budget: NodeBudget): WorkerConfig = copy(recipe = recipe.spending(budget))

    override fun withCoreRefinement(mode: CoreRefinementMode): BacktrackWorkerConfig = copy(coreRefinement = mode)

    fun withLpQueryObserver(observer: (String, Double?, LpQueryObservation) -> Unit): BacktrackWorkerConfig =
        copy(onLpQuery = observer)

    fun withGuidanceObserver(observer: (String, PooledGuidanceObservation) -> Unit): BacktrackWorkerConfig =
        copy(onGuidance = observer)

    fun withRootPointObserver(observer: (String, LpRootPointObservation) -> Unit): BacktrackWorkerConfig =
        copy(onRootPoint = observer)

    fun withBnbTuning(tuning: BnbTuning): BacktrackWorkerConfig = copy(bnbTuning = tuning)

    fun withBacktrackTuning(tuning: BacktrackTuning): BacktrackWorkerConfig = copy(backtrackTuning = tuning)

    fun withLpTuning(tuning: LpTuning): BacktrackWorkerConfig = copy(lpTuning = tuning)

    fun withSessionObserver(observer: (String, PropagationSession) -> Unit): BacktrackWorkerConfig {
        fun observing(delegate: VariableSelector): VariableSelector =
            object : TunableVariableSelector, VariableSelector by delegate {
                override fun fresh(): VariableSelector = observing(delegate.fresh())
                override fun withTuning(tuning: BacktrackTuning): VariableSelector =
                    observing(delegate.freshWithTuning(tuning))
                override fun onSessionCreated(session: PropagationSession) {
                    observer("bt/${recipe.label}", session)
                    delegate.onSessionCreated(session)
                }
            }
        val observed = BacktrackRecipe(recipe.origin, recipe.label) { seed, events ->
            recipe.build(seed, events).let { it.copy(variableSelector = observing(it.variableSelector)) }
        }
        return copy(recipe = observed)
    }

    val arm: BacktrackArm? get() = recipe.arm
    override val label: String get() = recipe.label

    override fun materialize(
        site: WorkerSite,
        objective: LinearObjective?,
        lsObjective: IncrementalObjective?,
    ): PortfolioWorker {
        val problem = site.problem
        val index = site.index
        var observedCutoff: Double? = null
        val evidenceModel = ModelIdentity.of(problem, objective)
        lateinit var worker: PortfolioWorker
        val matchedPools = site.poolsFor(evidenceModel)
        val workerLabel = "bt/${recipe.label}"
        var params = recipe.build(site.seed + 1000L + index, site.eventsFrom(workerLabel))
        // The gap is in the portfolio's objective units, which only a worker on the pooled model shares.
        params = params.copy(toleranceCheck = toleranceCheck,
            optimalityGap = optimalityGap?.takeIf { objective != null && matchedPools?.identity != null })
        onGuidance?.let { observe ->
            val previous = params.branchObserver
            params = params.copy(branchObserver = object : PooledGuidanceObserver {
                private val counts = IntArray(PooledGuidanceKind.entries.size)
                private val windowCounts = IntArray(PooledGuidanceKind.entries.size)
                override fun accepts(kind: PooledGuidanceKind): Boolean = when (kind) {
                    PooledGuidanceKind.IMPORT, PooledGuidanceKind.LOCAL -> counts[kind.ordinal] < 16
                    else -> counts[kind.ordinal] < 128 && windowCounts[kind.ordinal] < 8
                }
                override fun onGuidance(observation: PooledGuidanceObservation) {
                    counts[observation.kind.ordinal]++
                    windowCounts[observation.kind.ordinal]++
                    if (observation.kind == PooledGuidanceKind.IMPORT || observation.kind == PooledGuidanceKind.LOCAL) {
                        windowCounts.fill(0)
                    }
                    observe(workerLabel, observation)
                }
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    previous?.onAttempt(decision, context)
                }
                override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                    previous?.onCommit(decision, decisionLevel)
                }
            })
        }
        onRootPoint?.let { observe ->
            val previous = params.branchObserver
            val observer: SearchBranchAttemptObserver = if (previous is PooledGuidanceObserver) {
                object : PooledGuidanceObserver by previous, LpRootPointObserver {
                    override fun onRootPoint(event: LpRootPointObservation) = observe(workerLabel, event)
                }
            } else if (previous != null) {
                object : SearchBranchAttemptObserver by previous, LpRootPointObserver {
                    override fun onRootPoint(event: LpRootPointObservation) = observe(workerLabel, event)
                }
            } else {
                object : SearchBranchAttemptObserver, LpRootPointObserver {
                    override fun onAttempt(decision: SearchDecision, context: SearchContext) = Unit
                    override fun onRootPoint(event: LpRootPointObservation) = observe(workerLabel, event)
                }
            }
            params = params.copy(branchObserver = observer)
        }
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
            params = params.copy(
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
            (matchedPools?.acceptedIncumbents ?: matchedPools?.solutions)?.let { source ->
                params = params.copy(pooledIncumbents = source.metered(meter), solutionPhasing = true)
            }
        }
        // A pure CSP has no bound to prune on, so withBound is wired only when optimising.
        val withBound: ((BacktrackParams, () -> Double) -> BacktrackParams)? =
            if (objective != null) { p, supplier ->
                p.copy(objectiveBoundSupplier = if (onLpQuery == null) supplier else {
                    { supplier().also { observedCutoff = it } }
                })
            } else null
        val finite = LpSolveContext.forProblem(problem, numericalLp, tuning = lpTuning.engine)
        val context = onLpQuery?.let { observer ->
            finite.copy(onQuery = { observer(workerLabel, observedCutoff, it) })
        } ?: finite
        val bnbLpConfig = params.lpConfig
        val useBnbEngine = bnbLpConfig != null &&
            bnbLpConfig.resolved(LpTechnique.BOUNDING) &&
            params.componentFactory == null &&
            !problem.requiresRealCompletionSearch() &&
            !problem.statesRealChoices() &&
            isLinearBnbModel(problem) &&
            (recipe.arm == BacktrackArm.LpDefault ||
                recipe.arm == BacktrackArm.LpAggressive) &&
            !params.lpPlan.lbTreeSearch &&
            LpAutoConfig.resolve(problem, bnbLpConfig, params.lpPlan, objective, lpTuning).bounding
        if (useBnbEngine) {
            val bnbParams = params
            val cfg = requireNotNull(bnbLpConfig)
            fun bnbSearch(searchParams: BacktrackParams, readBound: () -> Double) = FiniteBnbSearch(
                problem = problem,
                objective = objective,
                params = searchParams,
                lpConfig = cfg,
                solveContext = context,
                readExternalBound = {
                    readBound().also { observedCutoff = it }
                },
                bnbConfig = BnbConfig(
                    branchingMode = if (searchParams.lpPlan.branching) {
                        BnbBranchingMode.RELIABILITY_PSEUDOCOST
                    } else {
                        BnbBranchingMode.FIRST_FRACTIONAL
                    },
                    rootCutRounds = cfg.resolved(LpTechnique.CUTS),
                    integralityTolerance = com.eignex.klause.lp.engine.lpIntegralityTolerance(
                        context.feasibilityTolerance,
                    ),
                    boundPruningTolerance = if (context.numericalDeductions) {
                        bnbBoundPruningTolerance(context.feasibilityTolerance)
                    } else {
                        0.0
                    },
                    dfsTieBreak = objective == null,
                    tuning = bnbTuning,
                    lpTuning = lpTuning,
                ),
                backtrackTuning = backtrackTuning,
                sharedBnbTrees = matchedPools?.bnbTrees?.takeIf {
                    searchParams.assumptions.isEmpty && searchParams.assumptions.deductions.isEmpty
                },
            )
            worker = if (objective != null) {
                PortfolioWorker.ofMinimize(
                    label = workerLabel,
                    armId = site.armId,
                    resumable = { readBound -> bnbSearch(bnbParams, readBound) },
                    assumptions = bnbParams.assumptions,
                ) { readBound, _, cancel, _ ->
                    sequence {
                        bnbSearch(bnbParams.withCancellation(cancel), readBound).use { search ->
                            val emitted = ArrayList<com.eignex.klause.result.MinimizeResult>()
                            val terminal = search.runSlice(cancel, Long.MAX_VALUE, -1L) { inc -> emitted.add(inc) }
                            for (inc in emitted) yield(inc)
                            terminal?.let { yield(it) }
                        }
                    }
                }
            } else {
                PortfolioWorker.ofSolve(
                    label = workerLabel,
                    armId = site.armId,
                    resumable = { BnbSolve(bnbSearch(bnbParams) { Double.POSITIVE_INFINITY }) },
                    assumptions = bnbParams.assumptions,
                ) { cancel, _ ->
                    BnbSolve(bnbSearch(bnbParams.withCancellation(cancel)) { Double.POSITIVE_INFINITY })
                        .use { search ->
                            search.runSlice(cancel, Long.MAX_VALUE, -1L)
                                ?: com.eignex.klause.result.SolveResult.Unknown(
                                    com.eignex.klause.result.TerminationReason.Cancelled,
                                    search.stats,
                                )
                        }
                }
            }.bindEvidence(evidenceModel).also {
                it.controlsObjectiveCutoff = objective != null
                it.atomicOptimizationOpening = objective != null
                it.sharedPools = matchedPools
                it.nativeProjection = matchedPools?.nativeProjection
                it.sharedPropagationIndexes = matchedPools?.propagationIndexes
                it.sharing = sharingOf(matchedPools, objective, params)
                it.sharingMeter = meter
                it.optimalityGap = bnbParams.optimalityGap
            }
            return worker.also { it.backtrackArm = recipe.arm }
        }
        val solver = BacktrackSolver(problem, context, matchedPools?.nativeProjection, backtrackTuning, lpTuning)
        val session = StatelessSession(solver)
        worker = PortfolioWorker.of(
            workerLabel,
            site.armId,
            session,
            params,
            objective = objective,
            withBound = withBound,
            withSharedIncumbents = if (objective != null) { p, shared -> p.copy(sharedIncumbents = shared) } else null,
        ).bindEvidence(evidenceModel).also {
            if (objective == null) it.booleanProofRecipe = BooleanProofRecipe(solver, params) { cancellation, open ->
                session.openOwnedSolve(params.withCancellation(cancellation)) { scoped ->
                    check(scoped.assumptions.numInts == 0 && scoped.assumptions.deductions.isEmpty &&
                        scoped.assumptions.bools == params.assumptions.bools) { "worker source condition changed" }
                    open()
                }
            }
            it.controlsObjectiveCutoff = objective != null
            it.atomicOptimizationOpening = objective != null && solver.hasAtomicOptimizationOpening(params)
            it.restartingSearch = params.emaRestart || params.adaptiveRestart ||
                params.lubyRestartBase != null
            it.sharedPools = matchedPools
            it.nativeProjection = matchedPools?.nativeProjection
            val sharedIndexes = matchedPools?.propagationIndexes
            solver.sharedPropagationIndexes = sharedIndexes
            solver.sharedRootLpPoint = matchedPools?.rootLpPoint
            it.sharedPropagationIndexes = sharedIndexes
            it.sharing = sharingOf(matchedPools, objective, params)
            it.sharingMeter = meter
            it.optimalityGap = params.optimalityGap
        }
        return worker.also { it.backtrackArm = recipe.arm }
    }

    // Peers exchange incumbents alone: every clause, floor and bound a scored search derives rests on its incumbent,
    // and the relaxation has no objective row to cut or bound.
    override fun materializeScored(site: WorkerSite, scorer: ObjectiveScorer): PortfolioWorker {
        val problem = site.problem
        val pools = site.pools
        val workerLabel = "bt/${recipe.label}"
        val built = recipe.build(site.seed + 1000L + site.index, site.eventsFrom(workerLabel))
        if (recipe.arm == BacktrackArm.CoreGuided || built.objectiveGuidedValues || built.lpPlan.lbTreeSearch) {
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
        val solver = BacktrackSolver(
            problem,
            LpSolveContext.forProblem(problem, numericalLp, tuning = lpTuning.engine),
            pools?.nativeProjection,
            backtrackTuning,
            lpTuning,
        )
        solver.sharedPropagationIndexes = pools?.propagationIndexes
        worker = PortfolioWorker.of(
            workerLabel,
            site.armId,
            StatelessSession(solver),
            params,
            scorer,
            withSharedIncumbents = { p, shared -> p.copy(sharedIncumbents = shared) },
            withBound = { p, supplier -> p.copy(objectiveBoundSupplier = supplier) },
        ).bindEvidence(identity).also {
            it.controlsObjectiveCutoff = true
            // Opening throws once its token fires, so an expired slice must not retire the arm.
            it.atomicOptimizationOpening = true
            // Never reported as a restarting search, whatever its restarts: the points it has covered live only in this
            // handle, and rebuilding it when it goes stale would drop the proof.
            it.sharedPools = pools
            it.nativeProjection = pools?.nativeProjection
            it.sharedPropagationIndexes = pools?.propagationIndexes
            it.sharingMeter = meter
            it.optimalityGap = params.optimalityGap
            it.backtrackArm = recipe.arm
        }
        return worker
    }

    companion object {
        fun ranked(kind: Kind): List<BacktrackWorkerConfig> =
            BacktrackCatalog.ranked(kind).map { BacktrackWorkerConfig(it) }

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

// Linear and Boolean-linear models are represented completely by the node LPs once conditional rows bind and
// disequalities split, so B&B branches without needing CDCL learning over non-linear CP globals.
internal fun isLinearBnbModel(problem: Problem): Boolean = problem.factors.all { factor ->
    when (factor) {
        is Linear -> factor.realVars.isEmpty() || factor.hasClosedRows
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
        if (intended != null) p.copy(lpConfig = intended.cappedUnder(ceiling))
        else if (ceiling.sourcePreparation == null || p.lpPlan.hasDefaultNumericalSettings()) p
        else p.copy(lpPlan = p.lpPlan.copy(sourcePreparation = ceiling.sourcePreparation))
    }

internal fun BacktrackRecipe.spending(budget: NodeBudget?): BacktrackRecipe {
    if (budget == null) return this
    return BacktrackRecipe(origin, label) { seed, onEvent -> build(seed, onEvent).copy(nodeBudget = budget) }
}
