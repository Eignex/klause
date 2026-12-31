package com.eignex.klause.localsearch

import com.eignex.klause.count.ApproxCountConfig
import com.eignex.klause.count.Count
import com.eignex.klause.count.ExactCountConfig
import com.eignex.klause.count.LeafCandidateCompleter
import com.eignex.klause.count.LeafCandidateDecision
import com.eignex.klause.count.SampleQuality
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.count.accurateSamplesWithCompleter
import com.eignex.klause.count.approximateCountWithCompleter
import com.eignex.klause.count.exactCountWithCompleter
import com.eignex.klause.count.withEffectiveCancellation
import com.eignex.klause.engine.NumberedOptimization
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.ResumableSolver
import com.eignex.klause.engine.SearchStream
import com.eignex.klause.engine.Solver
import com.eignex.klause.engine.asSearchStream
import com.eignex.klause.engine.inSourceOrder
import com.eignex.klause.factor.objective.MutableObjectiveBound
import com.eignex.klause.localsearch.strategy.Cbls
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.ProbSat
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SampleResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.search.ContinuousLocalSupport
import com.eignex.klause.solver.search.ResumableCandidateCompletion
import kotlin.random.Random

/**
 * Local-search [Solver]. The solver carries only strategy and restart policy, which searches share, so searches run
 * sequentially; assignments, RNGs and payloads belong to each draw. Root propagation is the only source of
 * refutation. [enumerate] is a sample stream that may repeat solutions.
 */
class LocalSearchSolver(
    override val problem: BakedProblem,
    /** Strategy for the satisfy phase, and for minimization through its [FeasibleDescent] when [optimizeStrategy]
     *  is null. */
    val strategy: SourceDrivenStrategy = Cbls(),
    /** Strategy driving both phases of [minimize], such as [Cbls] beside a [ProbSat.adaptive] satisfy strategy;
     *  null reuses [strategy]. */
    val optimizeStrategy: SourceDrivenStrategy? = null,
    /** Restart policy controlling diversification. */
    val restartPolicy: RestartPolicy = FixedCadenceRestart(),
    /** Restarts on models of at least 32 variables run one greedy pass setting each var to its cost-minimizing
     *  value. */
    val greedyRepairOnRestart: Boolean = true,
    /** Evaluates defined vars from the free ones after every restart, so only real constraints start violated. */
    val definitionalSweep: DefinitionalSweep? = null,
    /** Maintains [definitionalSweep]'s definitions after every move and excludes defined vars from move
     *  generation. Requires [definitionalSweep]. */
    val perMoveInvariants: Boolean = false,
    /** Decides candidates of a model with LP-only continuous columns, which are scored only in floating point, and
     *  also supplies continuous witnesses during model counting and [SampleQuality.ACCURATE] sampling (a point-only
     *  refutation leaves the discrete assignment undecided rather than excluding other continuous points). Without
     *  one, such a model is declined unless continuous support is attached for a scored [Objective]. */
    val completion: CandidateCompletion? = null,
) : ResumableSolver<LocalSearchParams>,
    ResumableOptimizer<LocalSearchParams> {

    internal var continuousSupport: ContinuousLocalSupport? = null
        private set

    internal var engine: LocalSearchEngine = newEngine(LocalSearchTuning.DEFAULT)
        private set

    private fun newEngine(
        tuning: LocalSearchTuning,
        model: BakedProblem = problem,
        sharesStrategyWith: LocalSearchEngine? = null,
        support: ContinuousLocalSupport? = continuousSupport,
    ): LocalSearchEngine = LocalSearchEngine(
        LocalSearchModel.of(model.compactRoot, tuning.scheduleWindow),
        strategy = strategy,
        optimizeStrategy = optimizeStrategy,
        restartPolicy = restartPolicy,
        greedyRepairOnRestart = greedyRepairOnRestart,
        definitionalSweep = definitionalSweep.takeIf { model === problem },
        perMoveInvariants = perMoveInvariants && model === problem,
        completion = completion,
        tuning = tuning,
        sharesStrategyWith = sharesStrategyWith,
        continuousSupport = support,
    )

    internal fun withTuning(tuning: LocalSearchTuning): LocalSearchSolver {
        if (tuning == engine.tuning) return this
        return copyWith(tuning = tuning, support = continuousSupport)
    }

    internal fun withContinuousSupport(support: ContinuousLocalSupport?): LocalSearchSolver {
        if (continuousSupport === support) return this
        return copyWith(tuning = engine.tuning, support = support)
    }

    private fun copyWith(tuning: LocalSearchTuning, support: ContinuousLocalSupport?): LocalSearchSolver {
        val copy = LocalSearchSolver(
            problem = problem,
            strategy = strategy,
            optimizeStrategy = optimizeStrategy,
            restartPolicy = restartPolicy,
            greedyRepairOnRestart = greedyRepairOnRestart,
            definitionalSweep = definitionalSweep,
            perMoveInvariants = perMoveInvariants,
            completion = completion,
        )
        copy.continuousSupport = support
        copy.engine = copy.newEngine(tuning, sharesStrategyWith = engine, support = support).also {
            it.objectiveBound = engine.objectiveBound
        }
        return copy
    }

    internal var objectiveBound: MutableObjectiveBound?
        get() = engine.objectiveBound
        set(value) {
            engine.objectiveBound = value
        }

    override fun describe(params: LocalSearchParams): String = engine.describe(params)

    override fun solve(params: LocalSearchParams): SolveResult = solve(params, warm = null)

    /**
     * Open a satisfaction walk whose assignment, RNG and restart state persist between slices. Consume and close
     * the handle before another search uses this solver's strategy and restart policy. Opening an overlapping
     * handle or executing another search throws [IllegalStateException]. Completion and failure release ownership.
     */
    override fun resumableSolve(params: LocalSearchParams): ResumableSolve = resumableSolve(params, warm = null)

    /**
     * Open an optimisation walk retaining its assignment, random state and restart policy across slices.
     * Opening an overlapping handle or executing another search throws [IllegalStateException]. Completion,
     * failure and [ResumableSearch.close] release ownership.
     */
    override fun resumable(objective: Objective, params: LocalSearchParams): ResumableSearch =
        resumable(objective, params, warm = null)

    override fun samples(params: LocalSearchParams): Sequence<Sample> = samples(params, warm = null)

    override fun enumerate(params: LocalSearchParams): Sequence<Sample> = samples(params, warm = null)

    override fun openSamples(params: LocalSearchParams): SearchStream<Sample> = openSamples(params, warm = null)

    override fun openEnumerate(params: LocalSearchParams): SearchStream<Sample> =
        openSamples(params, warm = null)

    internal val countingCompleter: LeafCandidateCompleter? = completion?.let { completer ->
        val refutesLeaf = (completer as? ResumableCandidateCompletion)?.refutesDiscreteLeaf == true
        LeafCandidateCompleter { candidate, cancellation ->
            when (val decision = completer.complete(candidate, cancellation)) {
                is Completion.Witness -> LeafCandidateDecision.Witness(decision.sample)
                is Completion.Refuted ->
                    if (refutesLeaf) LeafCandidateDecision.Refuted else LeafCandidateDecision.Undecided
                is Completion.Undecided -> LeafCandidateDecision.Undecided
            }
        }
    }

    override fun approximateCount(config: ApproxCountConfig): Count =
        problem.approximateCountWithCompleter(config, countingCompleter)

    override fun exactCount(config: ExactCountConfig): Sequence<Count> =
        problem.exactCountWithCompleter(config, countingCompleter)

    override fun samples(config: SamplingConfig, params: LocalSearchParams): Sequence<Sample> = when (config.quality) {
        SampleQuality.CHEAP -> samples(params)
        SampleQuality.ACCURATE -> problem.accurateSamplesWithCompleter(
            params.assumptions,
            config.withEffectiveCancellation(params.cancellation),
            countingCompleter,
        )
    }

    override fun openSamples(config: SamplingConfig, params: LocalSearchParams): SearchStream<Sample> =
        openSamples(config, params, warm = null)

    internal fun openSamples(
        config: SamplingConfig,
        params: LocalSearchParams,
        warm: WarmState?,
    ): SearchStream<Sample> =
        when (config.quality) {
            SampleQuality.CHEAP -> openSamples(params, warm)
            SampleQuality.ACCURATE -> engine.openSamples {
                problem.accurateSamplesWithCompleter(
                    params.assumptions,
                    config.withEffectiveCancellation(params.cancellation),
                    countingCompleter,
                )
            }
        }

    override fun openImprovements(objective: Objective, params: LocalSearchParams): SearchStream<MinimizeResult> =
        openImprovements(objective, params, warm = null)

    /** A [LocalSearchSession] that keeps learned factor weights across calls. */
    override fun session(): LocalSearchSession = LocalSearchSession(this)

    /**
     * Best-effort minimization under the hard constraints. Local search is incomplete, so the verdict is
     * [MinimizeResult.BestFound] or [MinimizeResult.Unknown], except a model root propagation refutes, which is
     * [MinimizeResult.Infeasible].
     *
     * An [objective] other than a [LinearObjective] is searched through its score. Moves at feasibility are graded by
     * the score of the point they reach, using the capabilities [objective] implements; a reported value is always
     * [Objective.evaluate] of the returned sample. A point the objective does not admit, or scores as non-finite,
     * guides the walk without being reported. Continuous columns are held where they were scored when a solution
     * allows it and are otherwise moved as little as possible, and the point is valued again. The descending strategy,
     * [optimizeStrategy] or else [strategy], must then be [FeasibleDescent.SelfOwned], and is otherwise rejected with
     * [IllegalArgumentException].
     */
    override fun minimize(objective: Objective, params: LocalSearchParams): MinimizeResult =
        improvements(objective, params, warm = null).last()

    override fun improvements(objective: Objective, params: LocalSearchParams): Sequence<MinimizeResult> =
        improvements(objective, params, warm = null)

    internal fun solve(params: LocalSearchParams, warm: WarmState?): SolveResult {
        val scope = scope(params) ?: return engine.solve(params, warm)
        return engine.solve(params.copy(assumptions = scope.compact), warm).inSourceOrder(scope)
    }

    internal fun resumableSolve(params: LocalSearchParams, warm: WarmState?): ResumableSolve {
        val scope = scope(params) ?: return engine.resumableSolve(params, warm)
        return engine.resumableSolve(params.copy(assumptions = scope.compact), warm).inSourceOrder(scope)
    }

    internal fun resumable(objective: Objective, params: LocalSearchParams, warm: WarmState?): ResumableSearch {
        if (problem.sourceLayout == null) return engine.resumable(objective, params, warm)
        val query = NumberedOptimization(problem, objective, params.assumptions, params.cancellation)
        val search = engineFor(query)
        return search.resumable(query.score, params.forQuery(query), warm.takeIf { search === engine })
            .inSourceOrder(query.scope)
    }

    internal fun samples(params: LocalSearchParams, warm: WarmState?): Sequence<Sample> {
        val scope = scope(params) ?: return engine.samples(params, warm)
        val active = engine.samples(params.copy(assumptions = scope.compact), warm)
        return active.drawGaps(scope, params.randomSeed)
    }

    internal fun openSamples(params: LocalSearchParams, warm: WarmState?): SearchStream<Sample> {
        val scope = scope(params) ?: return engine.openSamples(params, warm)
        val active = engine.openSamples(params.copy(assumptions = scope.compact), warm)
        return active.drawGaps(scope, params.randomSeed).asSearchStream(release = active::close)
    }

    internal fun improvements(
        objective: Objective,
        params: LocalSearchParams,
        warm: WarmState?,
    ): Sequence<MinimizeResult> {
        if (problem.sourceLayout == null) return engine.improvements(objective, params, warm)
        val query = NumberedOptimization(problem, objective, params.assumptions, params.cancellation)
        val search = engineFor(query)
        return search.improvements(query.score, params.forQuery(query), warm.takeIf { search === engine })
            .map { it.inSourceOrder(query.scope) }
    }

    internal fun openImprovements(
        objective: Objective,
        params: LocalSearchParams,
        warm: WarmState?,
    ): SearchStream<MinimizeResult> {
        if (problem.sourceLayout == null) return engine.openImprovements(objective, params, warm)
        val query = NumberedOptimization(problem, objective, params.assumptions, params.cancellation)
        val search = engineFor(query)
        return search.openImprovements(query.score, params.forQuery(query), warm.takeIf { search === engine })
            .inSourceOrder(query.scope)
    }

    private fun engineFor(query: NumberedOptimization): LocalSearchEngine =
        if (query.problem === problem.compactRoot) engine else newEngine(engine.tuning, query.problem, engine).also {
            it.objectiveBound = engine.objectiveBound
        }

    private fun LocalSearchParams.forQuery(query: NumberedOptimization): LocalSearchParams =
        copy(assumptions = query.scope.compact, lsObjective = null)

    private fun scope(params: LocalSearchParams): NumberedBooleanScope? =
        problem.sourceLayout?.let { NumberedBooleanScope(it, params.assumptions) }

    private fun Sequence<Sample>.drawGaps(scope: NumberedBooleanScope, seed: Long?): Sequence<Sample> = sequence {
        val random = seed?.let { Random(it) } ?: Random.Default
        for (sample in this@drawGaps) yield(scope.draw(sample, random.nextLong()))
    }

    /** Solve once and return a [SolveResult]. */
    fun solve(): SolveResult = solve(LocalSearchParams())

    /** Draw a single sample. */
    fun sample(): SampleResult = sample(LocalSearchParams())

    /** Lazily draw diverse samples. */
    fun samples(): Sequence<Sample> = samples(LocalSearchParams())

    /** Lazily draw samples; unlike a complete enumeration, duplicates may appear. */
    fun enumerate(): Sequence<Sample> = enumerate(LocalSearchParams())

    /** Optimise against [objective] under the hard constraints. */
    fun minimize(objective: Objective): MinimizeResult = minimize(objective, LocalSearchParams())

    /** Receiver of the `source` factories, which select this engine for an original model. */
    companion object
}
