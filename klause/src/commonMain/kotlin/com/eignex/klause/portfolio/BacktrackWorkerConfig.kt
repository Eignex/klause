package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PooledGuidanceKind
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.backtrack.PooledGuidanceObserver
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.bnb.FiniteBnbSearch
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.bounding.LpRootPointObserver
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.bounding.hasDefaultNumericalSettings
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.StatelessSession
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl

// The recipe owns the search config; this adapter owns only the run-time wiring (shared pools, bound
// pruning, event sink).
internal class BacktrackWorkerConfig(
    val recipe: BacktrackRecipe,
    internal val zeroObjectivePricing: LpZeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
    private val toleranceCheck: ((Sample) -> Boolean)? = null,
    private val coreRefinement: CoreRefinementMode = CoreRefinementMode.AUTO,
    private val onLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
    private val onGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
    private val numericalLp: Boolean = false,
    private val optimalityGap: OptimalityGap? = null,
    private val onRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
    private val scopeFirstIntegerRow: Boolean = false,
) : WorkerConfig {

    fun withToleranceCheck(check: (Sample) -> Boolean): BacktrackWorkerConfig =
        BacktrackWorkerConfig(recipe, zeroObjectivePricing, check, coreRefinement, onLpQuery, onGuidance, numericalLp,
            optimalityGap, onRootPoint, scopeFirstIntegerRow)

    override fun withNumericalLp(): BacktrackWorkerConfig =
        BacktrackWorkerConfig(recipe, zeroObjectivePricing, toleranceCheck, coreRefinement, onLpQuery, onGuidance, true,
            optimalityGap, onRootPoint, scopeFirstIntegerRow)

    fun withOptimalityGap(gap: OptimalityGap): BacktrackWorkerConfig =
        BacktrackWorkerConfig(recipe, zeroObjectivePricing, toleranceCheck, coreRefinement, onLpQuery, onGuidance,
            numericalLp, gap, onRootPoint, scopeFirstIntegerRow)

    override fun withNodeBudget(budget: NodeBudget): WorkerConfig =
        BacktrackWorkerConfig(recipe.spending(budget), zeroObjectivePricing, toleranceCheck, coreRefinement,
            onLpQuery, onGuidance, numericalLp, optimalityGap, onRootPoint, scopeFirstIntegerRow)

    override fun withCoreRefinement(mode: CoreRefinementMode): BacktrackWorkerConfig =
        BacktrackWorkerConfig(recipe, zeroObjectivePricing, toleranceCheck, mode, onLpQuery, onGuidance, numericalLp,
            optimalityGap, onRootPoint, scopeFirstIntegerRow)

    fun withIntegerRowLearning(scopeFirstRow: Boolean): BacktrackWorkerConfig =
        BacktrackWorkerConfig(recipe.editing { it.copy(integerRowLearning = true) }, zeroObjectivePricing,
            toleranceCheck, coreRefinement, onLpQuery, onGuidance, numericalLp, optimalityGap, onRootPoint,
            scopeFirstRow)

    fun withLpQueryObserver(observer: (String, Double?, LpQueryObservation) -> Unit): BacktrackWorkerConfig =
        BacktrackWorkerConfig(recipe, zeroObjectivePricing, toleranceCheck, coreRefinement, observer, onGuidance,
            numericalLp, optimalityGap, onRootPoint, scopeFirstIntegerRow)

    fun withGuidanceObserver(observer: (String, PooledGuidanceObservation) -> Unit): BacktrackWorkerConfig =
        BacktrackWorkerConfig(recipe, zeroObjectivePricing, toleranceCheck, coreRefinement, onLpQuery, observer,
            numericalLp, optimalityGap, onRootPoint, scopeFirstIntegerRow)

    fun withRootPointObserver(observer: (String, LpRootPointObservation) -> Unit): BacktrackWorkerConfig =
        BacktrackWorkerConfig(recipe, zeroObjectivePricing, toleranceCheck, coreRefinement, onLpQuery, onGuidance,
            numericalLp, optimalityGap, observer, scopeFirstIntegerRow)

    fun withSessionObserver(observer: (String, PropagationSession) -> Unit): BacktrackWorkerConfig {
        fun observing(delegate: VariableSelector): VariableSelector = object : VariableSelector by delegate {
            override fun fresh(): VariableSelector = observing(delegate.fresh())
            override fun onSessionCreated(session: PropagationSession) {
                observer("bt/${recipe.label}", session)
                delegate.onSessionCreated(session)
            }
        }
        val observed = BacktrackRecipe(recipe.origin, recipe.label) { seed, events ->
            recipe.build(seed, events).let { it.copy(variableSelector = observing(it.variableSelector)) }
        }
        return BacktrackWorkerConfig(observed, zeroObjectivePricing, toleranceCheck, coreRefinement, onLpQuery,
            onGuidance, numericalLp, optimalityGap, onRootPoint, scopeFirstIntegerRow)
    }

    val arm: BacktrackArm? get() = recipe.arm
    override val label: String get() = recipe.label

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
        var observedCutoff: Double? = null
        val evidenceModel = ModelIdentity.of(problem, objective)
        lateinit var worker: PortfolioWorker
        val matchedPools = pools?.takeIf { it.identity?.matches(evidenceModel) != false }
        val workerLabel = "bt/${recipe.label}"
        val workerEvent = onEvent?.let { sink -> { e: SearchEvent -> sink(workerLabel, e) } }
        var params = recipe.build(seed + 1000L + index, workerEvent)
        // The gap is in the portfolio's objective units, which only a worker on the pooled model shares.
        params = params.copy(zeroObjectivePricing = zeroObjectivePricing, toleranceCheck = toleranceCheck,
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
            val core = CoreGuidedWorkerConfig(params.nodeBudget, coreRefinement = coreRefinement,
                numericalLp = numericalLp) { coreParams }
            return core.materialize(
                problem, index, armId, seed, lsLambda, objective, lsObjective, definitionalSweep, onEvent, pools,
            ).also { it.backtrackArm = recipe.arm }
        }
        // Shared entries name the worker's position as their origin, so replicas of one arm are credited apart.
        val sharing = HashSet<Contribution>()
        val meter = SharingMeter()
        matchedPools?.clauses?.let {
            params = params.copy(
                clauseExchange = PoolClauseExchange(
                    it, origin = index, tally = matchedPools.contributions, meter = meter,
                ),
            )
            sharing += Contribution.Clause
        }
        matchedPools?.cuts?.let {
            params = params.copy(
                cutExchange = PoolCutExchange(it, origin = index, tally = matchedPools.contributions, meter = meter),
            )
            if (params.separatesCuts()) sharing += Contribution.Cut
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
                sharing += Contribution.Floor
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
                sharing += Contribution.Bound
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
        val finite = LpSolveContext.forProblem(problem, numericalLp)
        val context = onLpQuery?.let { observer ->
            finite.copy(onQuery = { observer(workerLabel, observedCutoff, it) })
        } ?: finite
        val bnbLpConfig = params.lpConfig
        val useBnbEngine = objective != null &&
            bnbLpConfig != null &&
            bnbLpConfig.resolved(LpTechnique.BOUNDING) &&
            params.componentFactory == null &&
            !problem.requiresRealCompletionSearch() &&
            !problem.statesRealChoices() &&
            isLinearBnbModel(problem) &&
            (recipe.arm == BacktrackArm.LpDefault ||
                recipe.arm == BacktrackArm.LpAggressive ||
                recipe.arm == BacktrackArm.LpLbTree) &&
            LpAutoConfig.resolve(problem, bnbLpConfig, params.lpPlan, objective).bounding
        if (useBnbEngine) {
            val bnbParams = params
            val cfg = requireNotNull(bnbLpConfig)
            worker = PortfolioWorker.ofMinimize(
                label = workerLabel,
                armId = armId,
                resumable = { readBound ->
                    FiniteBnbSearch(
                        problem = problem,
                        objective = requireNotNull(objective),
                        params = bnbParams,
                        lpConfig = cfg,
                        solveContext = context,
                        readExternalBound = {
                            readBound().also { observedCutoff = it }
                        },
                    )
                },
            ) { readBound, _, cancel, _ ->
                sequence {
                    FiniteBnbSearch(
                        problem = problem,
                        objective = requireNotNull(objective),
                        params = bnbParams.withCancellation(cancel),
                        lpConfig = cfg,
                        solveContext = context,
                        readExternalBound = {
                            readBound().also { observedCutoff = it }
                        },
                    ).use { search ->
                        val emitted = ArrayList<com.eignex.klause.solver.result.MinimizeResult>()
                        val terminal = search.runSlice(cancel, Long.MAX_VALUE, -1L) { inc -> emitted.add(inc) }
                        for (inc in emitted) yield(inc)
                        terminal?.let { yield(it) }
                    }
                }
            }.bindEvidence(evidenceModel).also {
                it.controlsObjectiveCutoff = true
                it.atomicOptimizationOpening = true
                it.sharedPools = matchedPools
                it.nativeProjection = matchedPools?.nativeProjection
                it.sharedPropagationIndexes = matchedPools?.propagationIndexes
                it.sharing = sharing.filterTo(HashSet()) { c -> c == Contribution.Floor }
                it.sharingMeter = meter
                it.optimalityGap = bnbParams.optimalityGap
            }
            return worker.also { it.backtrackArm = recipe.arm }
        }
        val solver = BacktrackSolver(
            problem, context, matchedPools?.nativeProjection, scopeFirstIntegerRow,
        )
        val session = StatelessSession(solver)
        worker = PortfolioWorker.of(
            workerLabel,
            armId,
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
            it.sharing = sharing
            it.sharingMeter = meter
            it.optimalityGap = params.optimalityGap
        }
        return worker.also { it.backtrackArm = recipe.arm }
    }

    // Peers exchange incumbents alone: every clause, floor and bound a scored search derives rests on its incumbent,
    // and the relaxation has no objective row to cut or bound.
    override fun materializeScored(
        problem: BakedProblem,
        scorer: ObjectiveScorer,
        index: Int,
        armId: Int,
        seed: Long,
        lsLambda: Double,
        definitionalSweep: DefinitionalSweep?,
        onEvent: ((worker: String, event: SearchEvent) -> Unit)?,
        pools: SharedPools?,
    ): PortfolioWorker {
        val workerLabel = "bt/${recipe.label}"
        val built = recipe.build(
            seed + 1000L + index, onEvent?.let { sink -> { e: SearchEvent -> sink(workerLabel, e) } },
        )
        if (recipe.arm == BacktrackArm.CoreGuided || built.objectiveGuidedValues || built.lpPlan.lbTreeSearch) {
            rejectScore()
        }
        val identity = ModelIdentity.of(problem, scorer.objective)
        val meter = SharingMeter()
        lateinit var worker: PortfolioWorker
        var params = built.copy(zeroObjectivePricing = zeroObjectivePricing, toleranceCheck = toleranceCheck,
            optimalityGap = optimalityGap)
        pools?.solutions?.let { exchange ->
            params = params.copy(
                improvedSolutionSink = incumbentSink(pools, identity, meter, params.cancellation) { worker },
                pooledIncumbents = exchange.metered(meter),
                solutionPhasing = true,
            )
        }
        val solver = BacktrackSolver(problem, LpSolveContext.forProblem(problem, numericalLp), pools?.nativeProjection)
        solver.sharedPropagationIndexes = pools?.propagationIndexes
        worker = PortfolioWorker.of(
            workerLabel,
            armId,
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

    private fun incumbentSink(
        pools: SharedPools,
        model: ModelIdentity,
        meter: SharingMeter,
        cancellation: ExecutionControl,
        worker: () -> PortfolioWorker,
    ): (Sample, Double) -> Unit = { sample, value ->
        meter.exported(SharingChannel.Incumbents, 1)
        meter.timed(SharingChannel.Incumbents) {
            val producer = worker().evidenceInvocation
            val consumer = worker().sharingInvocation
            val certificate = if (producer != null && consumer != null) {
                EvidenceCertificate.published(CompletedEnginePublication.Witness(producer, sample, value))
            } else null
            pools.offerSolution(model, sample, value, certificate, consumer, cancellation)
        }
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
            zeroObjectivePricing: LpZeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
            facts: ProblemFacts = ProblemFacts.assumed(kind),
            edit: ((BacktrackParams) -> BacktrackParams)? = null,
        ): List<BacktrackWorkerConfig> {
            require(count >= 1) { "count must be ≥ 1" }
            val order = BacktrackCatalog.ranked(kind, facts)
            return List(count) {
                BacktrackWorkerConfig(
                    order[it % order.size].editing(edit).capLp(lpCeiling).spending(nodeBudget),
                    zeroObjectivePricing,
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
