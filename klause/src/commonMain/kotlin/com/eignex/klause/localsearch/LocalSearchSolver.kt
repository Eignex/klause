package com.eignex.klause.localsearch

import com.eignex.klause.count.SampleQuality
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.count.accurateSamples
import com.eignex.klause.count.withEffectiveCancellation
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.ResumableSolver
import com.eignex.klause.engine.SearchStream
import com.eignex.klause.engine.Solver
import com.eignex.klause.factor.objective.MutableObjectiveBound
import com.eignex.klause.localsearch.strategy.Cbls
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.ProbSat
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SampleResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective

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
    /** Seeds elected structural globals ([ImplicitSeeding.electedImplicit]) feasible after each restart, so their
     *  structure-preserving moves are productive from the first step. */
    val seedImplicitOnRestart: Boolean = false,
    /** Decides candidates of a model with LP-only continuous columns, which are scored only in floating point.
     *  Without one, such a model is declined except by minimization of an [Objective] known only by its score, which
     *  completes its own candidates at the continuous values it scored, or at the nearest feasible ones. */
    val completion: CandidateCompletion? = null,
) : ResumableSolver<LocalSearchParams>,
    ResumableOptimizer<LocalSearchParams> {

    internal var engine: LocalSearchEngine = LocalSearchEngine(
        LocalSearchModel.of(problem),
        strategy = strategy,
        optimizeStrategy = optimizeStrategy,
        restartPolicy = restartPolicy,
        greedyRepairOnRestart = greedyRepairOnRestart,
        definitionalSweep = definitionalSweep,
        perMoveInvariants = perMoveInvariants,
        seedImplicitOnRestart = seedImplicitOnRestart,
        completion = completion,
    )
        private set

    internal fun withTuning(tuning: LocalSearchTuning): LocalSearchSolver {
        if (tuning == engine.tuning) return this
        val copy = LocalSearchSolver(
            problem = problem,
            strategy = strategy,
            optimizeStrategy = optimizeStrategy,
            restartPolicy = restartPolicy,
            greedyRepairOnRestart = greedyRepairOnRestart,
            definitionalSweep = definitionalSweep,
            perMoveInvariants = perMoveInvariants,
            seedImplicitOnRestart = seedImplicitOnRestart,
            completion = completion,
        )
        copy.engine = LocalSearchEngine(
            LocalSearchModel.of(problem, tuning.scheduleWindow),
            strategy = strategy,
            optimizeStrategy = optimizeStrategy,
            restartPolicy = restartPolicy,
            greedyRepairOnRestart = greedyRepairOnRestart,
            definitionalSweep = definitionalSweep,
            perMoveInvariants = perMoveInvariants,
            seedImplicitOnRestart = seedImplicitOnRestart,
            completion = completion,
            tuning = tuning,
        ).also { it.objectiveBound = engine.objectiveBound }
        return copy
    }

    internal var objectiveBound: MutableObjectiveBound?
        get() = engine.objectiveBound
        set(value) {
            engine.objectiveBound = value
        }

    override fun describe(params: LocalSearchParams): String = engine.describe(params)

    override fun solve(params: LocalSearchParams): SolveResult = engine.solve(params, warm = null)

    /**
     * Open a satisfaction walk whose assignment, RNG and restart state persist between slices. Consume and close
     * the handle before another search uses this solver's strategy and restart policy. Opening an overlapping
     * handle or executing another search throws [IllegalStateException]. Completion and failure release ownership.
     */
    override fun resumableSolve(params: LocalSearchParams): ResumableSolve = engine.resumableSolve(params)

    /**
     * Open an optimisation walk retaining its assignment, random state and restart policy across slices.
     * Opening an overlapping handle or executing another search throws [IllegalStateException]. Completion,
     * failure and [ResumableSearch.close] release ownership.
     */
    override fun resumable(objective: Objective, params: LocalSearchParams): ResumableSearch =
        engine.resumable(objective, params)

    override fun samples(params: LocalSearchParams): Sequence<Sample> = engine.samples(params, warm = null)

    override fun enumerate(params: LocalSearchParams): Sequence<Sample> = engine.samples(params, warm = null)

    override fun openSamples(params: LocalSearchParams): SearchStream<Sample> = engine.openSamples(params, warm = null)

    override fun openEnumerate(params: LocalSearchParams): SearchStream<Sample> =
        engine.openSamples(params, warm = null)

    override fun openSamples(config: SamplingConfig, params: LocalSearchParams): SearchStream<Sample> =
        openSamples(config, params, warm = null)

    internal fun openSamples(
        config: SamplingConfig,
        params: LocalSearchParams,
        warm: WarmState?,
    ): SearchStream<Sample> =
        when (config.quality) {
            SampleQuality.CHEAP -> engine.openSamples(params, warm)
            SampleQuality.ACCURATE -> engine.openSamples {
                problem.accurateSamples(params.assumptions, config.withEffectiveCancellation(params.cancellation))
            }
        }

    override fun openImprovements(objective: Objective, params: LocalSearchParams): SearchStream<MinimizeResult> =
        engine.openImprovements(objective, params, warm = null)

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
        engine.improvements(objective, params, warm = null).last()

    override fun improvements(objective: Objective, params: LocalSearchParams): Sequence<MinimizeResult> =
        engine.improvements(objective, params, warm = null)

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
