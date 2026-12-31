package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRelaxationConfig
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.count.ApproxCountConfig
import com.eignex.klause.count.Count
import com.eignex.klause.count.CountConfig
import com.eignex.klause.count.ExactCountConfig
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.count.scopedApproximateCountWithCompleter
import com.eignex.klause.count.scopedCountWithCompleter
import com.eignex.klause.count.scopedExactCountWithCompleter
import com.eignex.klause.engine.IncumbentBootstrapSearch
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.Optimizer
import com.eignex.klause.engine.RepairSearch
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.ResumableSolver
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.SearchStream
import com.eignex.klause.engine.Session
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.SliceWorkAccounting
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSession
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.result.withStats
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScore
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.resources.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.solver.resources.instructionAllowance
import com.eignex.klause.solver.validation.checkPointRestrictions
import com.eignex.klause.solver.validation.finite.finiteWitnessVerifier
import com.eignex.klause.stats.AlnsStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.lifetimeCancellation
import com.eignex.klause.util.runAll
import com.eignex.klause.util.suppressing
import com.eignex.klause.util.workScheduled
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.kumulant.bandit.univariate.RouletteWheelBandit
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.ceil
import kotlin.random.Random
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// Adaptive Large Neighborhood Search over an inner `Optimizer` (S. Ropke and D. Pisinger, "An Adaptive Large
// Neighborhood Search Heuristic for the Pickup and Delivery Problem with Time Windows", Transportation Science
// 40(4), 2006, https://doi.org/10.1287/trsc.1050.0135). Each iteration independent bandits pick a destroy and a
// repair operator, a randomized fraction of the variables is freed and the rest pinned via `Assumptions`, and
// both bandits are rewarded by whether the repair beat the best solution, which every neighbourhood is destroyed
// from: a complete repair can always return to its center, so its optimum is never worse. Rewards reach the bandits
// unchanged, so a bandit expecting Bernoulli probabilities needs rewards in `[0, 1]`.
//
// `LocalSearchParams.maxInstructions` also bounds the outer loop: each iteration is charged `flipsPerIteration`
// units whatever its repair spent, and the last iteration's `maxFlips` is clipped to the remaining budget. A
// resumable run retains paused bootstraps and releases the terminal CP bootstrap before local fallback. Once an
// incumbent is available, it retains the incumbent and CP repair session across slices.
internal class Alns(
    val inner: Optimizer<LocalSearchParams>,
    val destroyOperators: List<DestroyOperator> = DestroyOperator.Defaults,
    val repairOperators: List<RepairOperator> = RepairOperator.Defaults,
    // Each iteration draws the destroyed fraction of the variables uniformly from this range, alternating small
    // refining neighbourhoods with large diversifying ones.
    val minDestroyFraction: Double = 0.1,
    val maxDestroyFraction: Double = 0.4,
    // Optional explicit iteration cap for callers and tests; null funds ALNS from the containing solve budget.
    val maxIterations: Int? = null,
    val flipsPerIteration: Long = 1_000L,
    val newBestReward: Double = 3.0,
    val rejectedReward: Double = 0.0,
    // Drives every randomized component except caller-supplied bandits, so one seed reproduces a run.
    val rng: Random = Random.Default,
    val destroyBandit: UnivariateBandit = RouletteWheelBandit(destroyOperators.size, random = rng),
    val repairBandit: UnivariateBandit = RouletteWheelBandit(repairOperators.size, random = rng),
    // Lets repair operators keep factor weights and activity recency across iterations; activity-biased destroy
    // falls back to random without it.
    val session: LocalSearchSession? = null,
    // CP repair engine; null on a pure-LS ALNS.
    val backtrack: Optimizer<BacktrackParams>? = null,
    val backtrackParams: BacktrackParams? = null,
    // Every new best is offered to the exchange, and before each iteration ALNS adopts an unseen installed
    // incumbent that beats its own, so the next neighbourhood is destroyed from the global best. Null falls back
    // to LocalSearchParams.pooledIncumbents.
    val pooledIncumbents: IncumbentExchange<Sample, Double>? = null,
    private val literalSweep: DefinitionalSweep? = null,
    private val connectedRepairRelaxation: BacktrackRelaxationConfig? = null,
    private val weighted: WeightedAlns? = null,
    private val scored: ScoredAlns? = null,
) : ResumableOptimizer<LocalSearchParams>, ResumableSolver<LocalSearchParams> {

    init {
        require(destroyOperators.isNotEmpty()) { "Need at least one destroy operator" }
        require(repairOperators.isNotEmpty()) { "Need at least one repair operator" }
        require(destroyOperators.size == destroyBandit.nbrArms) {
            "destroyBandit arm count ${destroyBandit.nbrArms} doesn't match destroyOperators ${destroyOperators.size}"
        }
        require(repairOperators.size == repairBandit.nbrArms) {
            "repairBandit arm count ${repairBandit.nbrArms} doesn't match repairOperators ${repairOperators.size}"
        }
        require(minDestroyFraction in 0.0..1.0) { "minDestroyFraction must be in [0, 1], got $minDestroyFraction" }
        require(maxDestroyFraction in minDestroyFraction..1.0) {
            "maxDestroyFraction ($maxDestroyFraction) must be in [minDestroyFraction, 1]"
        }
        require(scored == null || weighted == null) { "an ALNS minimizes either soft clauses or a caller's score" }
        require(scored == null || destroyOperators.all { it in scored.destroyOperators }) {
            "a caller-scored ALNS destroys only through operators that read no linear objective"
        }
    }

    override val problem: BakedProblem get() = inner.problem
    override fun solve(params: LocalSearchParams) = inner.solve(params)
    override fun resumableSolve(params: LocalSearchParams): ResumableSolve =
        session?.resumableSolve(params)
            ?: checkNotNull((inner as? ResumableSolver<LocalSearchParams>)?.resumableSolve(params)) {
                "ALNS inner solver does not support resumable satisfaction"
            }
    override fun samples(params: LocalSearchParams) = inner.samples(params)
    override fun samples(config: SamplingConfig, params: LocalSearchParams): Sequence<Sample> =
        inner.samples(config, params)
    override fun openSamples(config: SamplingConfig, params: LocalSearchParams): SearchStream<Sample> =
        inner.openSamples(config, params)
    override fun enumerate(params: LocalSearchParams) = inner.enumerate(params)
    override fun approximateCount(config: ApproxCountConfig): Count = inner.approximateCount(config)
    override fun exactCount(config: ExactCountConfig): Sequence<Count> = inner.exactCount(config)
    override fun count(config: CountConfig): Count = inner.count(config)

    override fun session(): Session<LocalSearchParams> {
        val completer = (inner as? LocalSearchSolver)?.countingCompleter
        return object : StatelessSession<LocalSearchParams>(this) {
            override fun approximateCountScoped(assumptions: Assumptions, config: ApproxCountConfig): Count =
                solver.problem.scopedApproximateCountWithCompleter(assumptions, config, completer)

            override fun exactCountScoped(assumptions: Assumptions, config: ExactCountConfig): Sequence<Count> =
                solver.problem.scopedExactCountWithCompleter(assumptions, config, completer)

            override fun countScoped(assumptions: Assumptions, config: CountConfig): Count =
                solver.problem.scopedCountWithCompleter(assumptions, config, completer)
        }
    }

    internal var incumbentToleranceCheck: ((Sample) -> Boolean)? = backtrackParams?.toleranceCheck

    private var activeSearch = false
    private val adjacencyCache = AdjacencyCache()

    private inner class IncumbentSeeds(
        private val objective: Objective,
        private val params: LocalSearchParams,
    ) {
        private val exchange = pooledIncumbents ?: params.pooledIncumbents
        private var seenVersion = 0L
        private val toleranceCheck = incumbentToleranceCheck
        private val assumptions = backtrackParams?.assumptions?.mergedWith(params.assumptions) ?: params.assumptions
        private var supplied = false

        fun acquire(current: Sample?, cancellation: ExecutionControl): Sample? {
            if (cancellation() || session?.depth?.let { it > 0 } == true) return null
            var best = current
            if (!supplied) {
                params.initialAssignment?.let { if (accepts(it, best, cancellation)) best = it }
                supplied = !cancellation()
            }
            if (cancellation()) return best.takeUnless { it === current }
            val fresh = exchange?.current()
            if (fresh != null && fresh.version > seenVersion) {
                // Pooled incumbents are engine results; only this worker's own pins are a new obligation.
                val raw = fresh.assignment
                val point = if (weighted != null) weighted.projectPooled(raw, cancellation) else raw
                if (point != null && point !== current && point.numBoolVars == problem.numBoolVars &&
                    point.numIntVars == problem.numIntVars && fresh.objective.isFinite() &&
                    improves(point, best, cancellation) &&
                    checkPointRestrictions(point, assumptions, cancellation) == null
                ) {
                    best = point
                }
                if (!cancellation()) seenVersion = fresh.version
            }
            return best.takeUnless { it === current }
        }

        // A caller-supplied starting point is outside every engine, so it is the one seed checked against the source.
        private fun accepts(sample: Sample, current: Sample?, cancellation: ExecutionControl): Boolean {
            // The candidate claims no value, so the check reads no objective.
            val checked = finiteWitnessVerifier(problem, null, cancellation, toleranceCheck, assumptions)
                .verify(Candidate(sample, null))
            return checked is Verification.Accepted && !cancellation() && improves(sample, current, cancellation)
        }

        private fun improves(sample: Sample, current: Sample?, cancellation: ExecutionControl): Boolean {
            val cost = weighted?.objective
            if (cost != null) {
                val value = cost.evaluateExact(sample, cancellation) ?: return false
                return current == null || cost.evaluateExact(current, cancellation)?.let { value < it } == true
            }
            if (objective is LinearObjective) {
                return objective.evaluate(sample).isFinite() &&
                    (current == null || objective.evaluateExact(sample) < objective.evaluateExact(current))
            }
            return scoreOf(objective, sample) < (current?.let { scoreOf(objective, it) } ?: ObjectiveScore.NONE)
        }

        fun publish(sample: Sample, value: Double, cancellation: ExecutionControl) {
            val target = exchange ?: return
            if (weighted != null) {
                if (target.current()?.let { value >= it.objective } == true) return
                val extended = weighted.extendPooled(sample, cancellation) ?: return
                target.offer(extended, value)
            } else if (target.current()?.assignment !== sample) {
                target.offer(sample, value)
            }
        }
    }

    // The score of sample: one it holds is not computed again.
    private fun scoreOf(objective: Objective, sample: Sample): ObjectiveScore = when {
        scored != null -> ObjectiveScore.binary64(scored.score(sample))
        objective is LinearObjective && sample.symbolicReals == null ->
            ObjectiveScore.exact(objective.evaluateExact(sample))
        else -> ObjectiveScore.binary64(objective.evaluate(sample))
    }

    // Minimizes a linear objective, or the score this ALNS was built for, valuing every point it holds, returns or
    // shares by it.
    override fun minimize(objective: Objective, params: LocalSearchParams): MinimizeResult =
        minimizeRun(searchedObjective(objective), params).withSourceSemantics(problem.semantics)

    @Suppress("TooGenericExceptionCaught", "ThrowingExceptionFromFinally")
    private fun minimizeRun(objective: Objective, params: LocalSearchParams): MinimizeResult {
        check(!activeSearch) { "an ALNS handle is active" }
        scored?.beginRun()
        val telemetry = AlnsStatsSink()
        val seeds = IncumbentSeeds(objective, params)
        val initialSample = seeds.acquire(null, params.cancellation) ?: run {
            if (params.cancellation()) return MinimizeResult.Unknown(TerminationReason.Cancelled)
            val initialResult = bootstrapIncumbent(objective, params, telemetry)
            initialResult.assignment ?: return withTelemetry(initialResult, telemetry.snapshot())
        }
        val initialCost = weighted?.let {
            it.objective.evaluateExact(initialSample, params.cancellation)
                ?: return MinimizeResult.Unknown(TerminationReason.Cancelled, SolveStats(alns = telemetry.snapshot()))
        }
        val search = NeighborhoodSearch(objective, params, initialSample, telemetry, seeds, initialCost)
        var primaryFailure: Throwable? = null
        try {
            return search.advance(params)
        } catch (failure: Throwable) {
            primaryFailure = failure
            throw failure
        } finally {
            primaryFailure.suppressing { search.close() }
        }
    }

    override fun resumable(objective: Objective, params: LocalSearchParams): ResumableSearch {
        val searched = searchedObjective(objective)
        check(!activeSearch) { "an ALNS handle is active" }
        scored?.beginRun()
        activeSearch = true
        return RetainedSearch(searched, params)
    }

    // What the engines are handed: the linear objective itself, or the scorer they share with this ALNS.
    private fun searchedObjective(objective: Objective): Objective {
        if (scored == null) {
            require(objective is LinearObjective) {
                "this ALNS minimizes only a LinearObjective; another Objective needs one built with a ScoredAlns"
            }
            return objective
        }
        require(scored.objective === objective) { "this ALNS was not built for the given objective" }
        return scored.scorer
    }

    private inner class NeighborhoodSearch(
        private val objective: Objective,
        params: LocalSearchParams,
        initialSample: Sample,
        private val telemetry: AlnsStatsSink,
        private val pooled: IncumbentSeeds,
        initialCost: BigFraction?,
        initialCancellation: ExecutionControl = params.cancellation,
    ) : AutoCloseable {
        var bestSample = initialSample
            private set
        private var bestScore = initialCost?.let(ObjectiveScore::exact) ?: scoreOf(objective, initialSample)
        val bestObj: Double get() = bestScore.value
        private var repairSearch: RepairSearch? = null
        private var connectedWorkRemainder = 0L
        private val connected = connectedRepairRelaxation?.let { relaxation ->
            val solver = backtrack as? BacktrackSolver ?: return@let null
            val params = backtrackParams ?: return@let null
            val linear = objective as? LinearObjective ?: return@let null
            ConnectedDiffnRepair(solver, linear, params, relaxation)
        }
        private var repairOpened = false
        private var closed = false
        private var currentCancellation = params.cancellation
        private val repairCancellation = cancelledWhen({ currentCancellation.deadline() },
            { currentCancellation.workScheduled() },
            { currentCancellation.stopPolling }) {
            currentCancellation() || backtrackParams?.cancellation?.invoke() == true
        }
        private var iter = 0L

        init {
            pooled.publish(bestSample, bestObj, initialCancellation)
        }

        fun adopt(
            sample: Sample,
            publish: Boolean = true,
            cancellation: ExecutionControl = currentCancellation,
        ): Boolean {
            val exact = weighted?.let { it.objective.evaluateExact(sample, cancellation) ?: return false }
            if (!improves(sample, exact)) return false
            bestSample = sample
            bestScore = exact?.let(ObjectiveScore::exact) ?: scoreOf(objective, sample)
            if (publish) pooled.publish(sample, bestObj, cancellation)
            return true
        }

        private fun improves(sample: Sample, exact: BigFraction?): Boolean = when {
            exact != null -> exact < checkNotNull(bestScore.exact)
            objective is LinearObjective -> objective.evaluateExact(sample) < objective.evaluateExact(bestSample)
            else -> scoreOf(objective, sample) < bestScore
        }

        fun finished(params: LocalSearchParams): Boolean =
            (maxIterations != null && iter >= maxIterations) ||
                params.maxInstructions?.let { telemetry.outerAllowance >= it } == true ||
                params.nodeBudget?.allowance?.movesLeft() == 0L

        fun advance(
            params: LocalSearchParams,
            onIncumbent: ((MinimizeResult.BestFound) -> Unit)? = null,
            sliceWork: Long = -1L,
            instructionsPerWork: Double = LS_INSTRUCTIONS_PER_WORK,
        ): MinimizeResult.BestFound {
            check(!closed) { "the ALNS neighborhood search is closed" }
            currentCancellation = params.cancellation
            val instructionBudget = params.maxInstructions
            val nodeBudget = params.nodeBudget
            val offeredWork = connectedOffer(params, sliceWork, instructionsPerWork)
            // A bound scope or an offer that can take the entire containing allowance keeps first priority.
            val deferOffer = iter > 0 && connected?.hasBoundScope == false && instructionBudget != null &&
                instructionBudget != Long.MAX_VALUE && (nodeBudget == null || offeredWork < nodeBudget.decisionsLeft())
            var reservation = if (deferOffer) connectedCharge(offeredWork, params, instructionsPerWork) else 0L
            var instructionsUsed = if (reservation == 0L) {
                advanceConnected(params, onIncumbent, offeredWork, instructionsPerWork)
            } else 0L
            if ((instructionBudget != null && instructionsUsed >= instructionBudget) ||
                nodeBudget?.allowance?.movesLeft() == 0L
            ) {
                return result()
            }
            var initializationInterrupted = false
            if (!repairOpened && !params.cancellation()) {
                val started = TimeSource.Monotonic.markNow()
                try {
                    repairSearch = backtrackParams?.copy(cancellation = repairCancellation)?.let { openRepair(it) }
                    telemetry.repairCpNodes += repairSearch?.stats?.search?.nodes?.sum?.toLong() ?: 0L
                    repairOpened = true
                } catch (failure: SearchInitializationCancelled) {
                    telemetry.repairCpNodes += failure.stats.search.nodes.sum.toLong()
                    initializationInterrupted = true
                } finally {
                    telemetry.repairNanos += started.elapsedNow().inWholeNanoseconds
                }
            }
            if (initializationInterrupted) return result()

            fun useReservation() {
                if (reservation == 0L) return
                reservation = 0L
                if (params.cancellation() || nodeBudget?.allowance?.movesLeft() == 0L) return
                instructionsUsed += advanceConnected(params, onIncumbent, offeredWork, instructionsPerWork)
            }

            while (maxIterations == null || iter < maxIterations) {
                val ordinaryLeft = instructionBudget?.let { it - instructionsUsed - reservation } ?: Long.MAX_VALUE
                if (ordinaryLeft <= 0L) {
                    if (reservation == 0L) break
                    useReservation()
                    continue
                }
                if (params.cancellation() || nodeBudget?.allowance?.movesLeft() == 0L) break
                // Clipped to the remaining budget so the last iteration can't overshoot by a whole flipsPerIteration.
                val iterFlips = minOf(
                    flipsPerIteration,
                    ordinaryLeft,
                    nodeBudget?.allowance?.movesLeft() ?: Long.MAX_VALUE,
                )
                val remainingSliceWork = if (ordinaryLeft == Long.MAX_VALUE) {
                    Long.MAX_VALUE
                } else {
                    ceil(ordinaryLeft / instructionsPerWork).toLong().coerceAtLeast(1L)
                }
                val remainingWork = minOf(
                    remainingSliceWork,
                    nodeBudget?.decisionsLeft()?.coerceAtLeast(1L) ?: Long.MAX_VALUE,
                )
                val perIterParams = params.copy(
                    maxFlips = iterFlips,
                    randomSeed = if (params.randomSeed != null || params.cancellation.workScheduled()) {
                        rng.nextLong()
                    } else null,
                    // The iteration's allowance is charged below, whatever its repair spends.
                    nodeBudget = null,
                )
                fun chargeOuter(instructions: Long) {
                    instructionsUsed = saturatedAdd(instructionsUsed, instructions)
                    telemetry.outerAllowance = saturatedAdd(telemetry.outerAllowance, instructions)
                    nodeBudget?.allowance?.spendMoves(instructions)
                }
                pooled.acquire(bestSample, params.cancellation)?.let { sample ->
                    if (adopt(sample, publish = false)) onIncumbent?.invoke(result())
                }
                val destroyIdx = destroyBandit.choose()
                val repairIdx = repairBandit.choose()
                val destroyFraction = if (maxDestroyFraction > minDestroyFraction) {
                    minDestroyFraction + rng.nextDouble() * (maxDestroyFraction - minDestroyFraction)
                } else {
                    minDestroyFraction
                }
                val destroyed = destroyOperators[destroyIdx].destroy(
                    DestroyRequest(
                        rng, inner.problem, bestSample, objective, destroyFraction, params.assumptions,
                        params.cancellation, adjacencyCache,
                    ),
                )
                val freed = if (params.cancellation()) null else {
                    RepairScope.effective(destroyed, params.assumptions, literalSweep, params.cancellation)
                }
                val outerVisits = problem.numBoolVars.toLong() + problem.numIntVars.toLong() +
                    problem.factors.size.toLong()
                val outerWork = (outerVisits / PROPAGATION_WORK_PER_NODE).coerceAtLeast(1L)
                if (freed == null || params.cancellation()) {
                    chargeOuter(iterFlips)
                    iter++
                    break
                }
                if (freed.isEmpty) {
                    chargeOuter(iterFlips)
                    destroyBandit.update(destroyIdx, rejectedReward)
                    repairBandit.update(repairIdx, rejectedReward)
                    iter++
                    continue
                }

                val pinAssumptions = RepairScope.pins(inner.problem, bestSample, freed).mergedWith(params.assumptions)
                if (params.cancellation()) {
                    chargeOuter(iterFlips)
                    iter++
                    break
                }
                var iterNodes = 0L
                var iterMoves = 0L
                var iterCpWork = 0L
                val repairOp = repairOperators[repairIdx]
                val context = RepairContext(
                    inner, perIterParams, objective, pinAssumptions, bestSample, freed, rng, session,
                    backtrack = backtrack, backtrackParams = backtrackParams,
                    repairSearch = repairSearch, bestObjective = bestScore.upperValue,
                    recordInnerWork = { nodes, moves ->
                        iterNodes += nodes
                        iterMoves += moves
                        telemetry.repairCpNodes += nodes
                        telemetry.repairLsMoves += moves
                    },
                    recordInnerCpWork = { work ->
                        iterCpWork = saturatedAdd(iterCpWork, work)
                    },
                    recordRepairResult = scored?.let { score -> { result: MinimizeResult -> score.hold(result) } },
                    weightedObjective = weighted?.objective,
                    incumbentScore = scored?.let { bestObj },
                    maxRepairDecisions = remainingWork,
                    maxRepairWork = remainingWork,
                )
                val repairStarted = TimeSource.Monotonic.markNow()
                val repaired = repairOp.repair(context)
                telemetry.repairNanos += repairStarted.elapsedNow().inWholeNanoseconds
                // CP repairs charge actual search work (decisions plus scaled propagation/LP work) and outer
                // destroy/pin scan work in instruction units rather than a flat flipsPerIteration, while
                // local-search and custom repairs retain their deterministic allowance floor.
                val cpRepair = repairOp is BacktrackRepair || iterNodes > 0L || iterCpWork > 0L
                val totalCpWork = if (cpRepair) maxOf(iterNodes, iterCpWork, outerWork) else 0L
                val iterCharge = if (cpRepair) {
                    val cpInstructions = ceil(totalCpWork * instructionsPerWork).toLong().coerceAtLeast(1L)
                    saturatedAdd(cpInstructions, iterMoves)
                } else {
                    maxOf(iterFlips, iterMoves)
                }
                instructionsUsed = saturatedAdd(instructionsUsed, iterCharge)
                telemetry.outerAllowance = saturatedAdd(telemetry.outerAllowance, iterCharge)
                if (nodeBudget != null) {
                    val cpAlreadyCharged = repairOp is BacktrackRepair && backtrackParams?.nodeBudget === nodeBudget
                    // Global node budgets price CP search decisions consistently across engines; scaled
                    // propagation work is billed to nodeBudget only under deterministic work scheduling.
                    val budgetCpWork = if (params.cancellation.workScheduled) {
                        totalCpWork
                    } else {
                        iterNodes.coerceAtLeast(1L)
                    }
                    if (cpAlreadyCharged) {
                        val extra = (budgetCpWork - iterNodes).coerceAtLeast(0L)
                        if (extra > 0L) nodeBudget.allowance.spendWork(extra)
                        if (iterMoves > 0L) nodeBudget.allowance.spendMoves(iterMoves)
                    } else if (cpRepair) {
                        nodeBudget.allowance.spendWork(budgetCpWork)
                        if (iterMoves > 0L) nodeBudget.allowance.spendMoves(iterMoves)
                    } else {
                        nodeBudget.allowance.spendMoves(iterCharge)
                    }
                }
                if (repaired == null) {
                    destroyBandit.update(destroyIdx, rejectedReward)
                    repairBandit.update(repairIdx, rejectedReward)
                    iter++
                    continue
                }
                val repairedExact = weighted?.let {
                    it.objective.evaluateExact(repaired, params.cancellation) ?: break
                }
                val repairedScore = repairedExact?.let(ObjectiveScore::exact) ?: scoreOf(objective, repaired)

                val isNewBest = improves(repaired, repairedExact)
                val reward = if (isNewBest) newBestReward else rejectedReward
                destroyBandit.update(destroyIdx, reward)
                repairBandit.update(repairIdx, reward)

                if (isNewBest) {
                    bestSample = repaired
                    bestScore = repairedScore
                    pooled.publish(repaired, repairedScore.value, params.cancellation)
                    onIncumbent?.invoke(result())
                    useReservation()
                }
                iter++
            }

            useReservation()
            return result()
        }

        // A retained search rebinds an objective row, which a score does not have, so each repair of a scored run
        // opens a fresh one.
        private fun openRepair(params: BacktrackParams): RepairSearch? = weighted?.openRepair(params)
            ?: (objective as? LinearObjective)?.let {
                (backtrack as? BacktrackSolver)?.openRepair(it, params, ownsWorkDebt = false)
            }

        private fun connectedOffer(
            params: LocalSearchParams,
            sliceWork: Long,
            instructionsPerWork: Double,
        ): Long {
            if (connected == null || connected.rejected) return 0L
            val slice = minOf((connectedInstructions(params) / instructionsPerWork).toLong(),
                if (sliceWork < 0L) Long.MAX_VALUE else sliceWork)
            if (slice == 0L || params.cancellation() || params.nodeBudget?.allowance?.movesLeft() == 0L) return 0L
            val fractional = slice % CONNECTED_REPAIR_SHARE + connectedWorkRemainder
            val work = slice / CONNECTED_REPAIR_SHARE + fractional / CONNECTED_REPAIR_SHARE
            connectedWorkRemainder = fractional % CONNECTED_REPAIR_SHARE
            return work
        }

        private fun connectedInstructions(params: LocalSearchParams): Long =
            params.maxInstructions?.takeUnless { it == Long.MAX_VALUE } ?: CONNECTED_REPAIR_INSTRUCTIONS

        private fun connectedCharge(work: Long, params: LocalSearchParams, instructionsPerWork: Double): Long =
            ceil(work * instructionsPerWork).toLong().coerceAtMost(connectedInstructions(params))

        private fun advanceConnected(
            params: LocalSearchParams,
            onIncumbent: ((MinimizeResult.BestFound) -> Unit)?,
            work: Long,
            instructionsPerWork: Double,
        ): Long {
            if (work == 0L) return 0L
            val repair = checkNotNull(connected)
            val started = TimeSource.Monotonic.markNow()
            val step = repair.advance(params.assumptions,
                params.cancellation.shorten(1.0 / CONNECTED_REPAIR_SHARE), work) {
                pooled.acquire(bestSample, params.cancellation)?.let { sample ->
                    if (adopt(sample, publish = false)) onIncumbent?.invoke(result())
                }
                bestSample
            }
            telemetry.repairNanos += started.elapsedNow().inWholeNanoseconds
            telemetry.repairCpNodes += step.nodes
            if (params.cancellation.workScheduled()) telemetry.repairDebt = repair.debt
            val charged = connectedCharge(step.work, params, instructionsPerWork)
            telemetry.outerAllowance += charged
            if (step.sample != null && adopt(step.sample)) {
                onIncumbent?.invoke(result())
            }
            return charged
        }

        fun result() = MinimizeResult.BestFound(
            sample = bestSample,
            objective = bestObj,
            reason = TerminationReason.BudgetExhausted,
            stats = SolveStats(alns = telemetry.snapshot()),
            semantics = problem.semantics,
        )

        override fun close() {
            if (closed) return
            closed = true
            closeSearches(listOf(repairSearch, connected))
        }
    }

    // A hybrid ALNS seeds with a budget-bounded complete solve, which reaches a first feasible fast on
    // feasibility-tight problems where local search may leave no incumbent at all. It takes a fraction of the run's
    // budget, with ALNS_BOOTSTRAP_DECISIONS as the safeguard for a deadline-free run; otherwise local search seeds.
    private fun bootstrapIncumbent(
        objective: Objective,
        params: LocalSearchParams,
        telemetry: AlnsStatsSink,
    ): MinimizeResult {
        val engine = backtrack
        if (engine != null) {
            val base = backtrackParams ?: BacktrackParams()
            val started = TimeSource.Monotonic.markNow()
            val cpResult = engine.minimize(
                objective,
                base.withAssumptions(params.assumptions).copy(maxDecisions = ALNS_BOOTSTRAP_DECISIONS)
                    .withCancellation(params.cancellation.shorten(ALNS_BT_BOOTSTRAP_FRACTION)),
            )
            scored?.hold(cpResult)
            telemetry.bootstrapCpMillis += started.elapsedNow().inWholeMilliseconds
            telemetry.bootstrapCpNodes += cpResult.stats.search.nodes.sum.toLong()
            if (cpResult.assignment != null) return cpResult
            if (params.cancellation()) return MinimizeResult.Unknown(TerminationReason.Cancelled)
        }
        val started = TimeSource.Monotonic.markNow()
        val result = session?.minimize(objective, params) ?: inner.minimize(objective, params)
        scored?.hold(result)
        telemetry.bootstrapLsMillis += started.elapsedNow().inWholeMilliseconds
        telemetry.bootstrapLsMoves += result.stats.ls.moves.sum.toLong()
        return result
    }

    @Suppress("TooGenericExceptionCaught", "UNCHECKED_CAST")
    private inner class RetainedSearch(
        private val objective: Objective,
        private val params: LocalSearchParams,
    ) : InstructionSlicedSearch, IncumbentBootstrapSearch {
        private val telemetry = AlnsStatsSink()
        private val seeds = IncumbentSeeds(objective, params)
        private var cpBootstrap: ResumableSearch? = null
        private var lsBootstrap: ResumableSearch? = null
        private var cpAttempted = false
        private var lsAttempted = false
        private var cpFinished = backtrack == null
        private var cpBootstrapDebt = 0L
        private var ordinaryRepairDebt = 0L
        private var lsFinished = false
        private var bootstrapStats = SolveStats.EMPTY
        private var neighborhood: NeighborhoodSearch? = null
        private var verdict: MinimizeResult? = null
        private var closed = false

        override var chargedInstructions = 0L
            private set
        override val auxiliaryWork: Long
            get() = saturatedAdd(saturatedAdd(cpBootstrapDebt, telemetry.repairDebt), ordinaryRepairDebt)

        override val isDone: Boolean get() = verdict != null
        override val bootstrapPending: Boolean get() = neighborhood == null && !closed
        override val work: Long get() = (chargedInstructions / LS_INSTRUCTIONS_PER_WORK).toLong()
        override val preparationPending: Boolean
            get() = neighborhood == null && !closed &&
                (cpBootstrap?.preparationPending == true || !lsAttempted ||
                    (lsBootstrap?.isDone == false && lsBootstrap?.stats?.ls?.moves?.sum == 0.0))

        override val stats: SolveStats
            get() {
                observeBootstrapWork()
                val base = lsBootstrap?.stats ?: bootstrapStats
                return base.copy(alns = telemetry.snapshot())
            }

        override fun runSlice(
            allowance: SliceAllowance,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? {
            verdict?.let { return it }
            check(!closed) { "the ALNS handle is closed" }
            val global = allowance.global
            val sliceMillis = allowance.millis
            // Instructions priced here from the nodes already carry the whole allowance.
            val sliceWork = if (allowance.instructions == null) -1L else allowance.nodes
            val sliceInstructions = allowance.instructions ?: instructionAllowance(allowance.nodes)
            val instructionsPerWork = allowance.instructionsPerWork ?: LS_INSTRUCTIONS_PER_WORK
            require(sliceInstructions >= 0L) { "slice instructions must be non-negative" }
            val token = if (sliceMillis == Long.MAX_VALUE) {
                params.cancellation.lifetimeCancellation() or global
            } else {
                params.cancellation.lifetimeCancellation() or global or ExecutionControl.after(sliceMillis.milliseconds)
            }
            if (sliceInstructions == 0L || token()) return null
            val chargeUpFront = sliceInstructions != Long.MAX_VALUE && sliceMillis == Long.MAX_VALUE
            // Work-scheduled finite LNS segments are charged their offered scheduling allowance up front;
            // wall-clock bounded segments charge actual work spent before the slice deadline.
            if (chargeUpFront) charge(sliceInstructions)
            val before = telemetry.bootstrapLsMoves + telemetry.outerAllowance
            var cpWork = 0L
            try {
                if (token()) return null
                cpWork = if (neighborhood == null) bootstrapCp(token, sliceWork, chargeUpFront, onIncumbent) else 0L
                if (cpFinished) closeCpBootstrap()
                val remainingWork = if (cpWork == 0L) sliceWork else (sliceWork - cpWork).coerceAtLeast(0L)
                val remainingInstructions = when {
                    cpWork == 0L -> sliceInstructions
                    remainingWork == 0L -> 0L
                    else -> minOf(sliceInstructions, (remainingWork * instructionsPerWork).toLong().coerceAtLeast(1L))
                }
                val localBootstrap = neighborhood == null && remainingInstructions > 0L && !token() && !lsFinished
                if (localBootstrap) {
                    bootstrapLs(token, remainingInstructions, onIncumbent)
                }
                val search = neighborhood
                if (search == null) {
                    if (cpFinished && lsFinished) {
                        return finish(MinimizeResult.Unknown(TerminationReason.BudgetExhausted, stats))
                    }
                    return null
                }
                closeBootstrap()
                if (search.finished(params)) return finish(search.result())
                // A local bootstrap following paid CP has the residual grant until the next slice.
                if (remainingInstructions == 0L || (cpWork > 0L && localBootstrap) || token()) return null
                advanceNeighborhood(
                    search, token, remainingInstructions, remainingWork, instructionsPerWork, chargeUpFront,
                    onIncumbent,
                )
                return if (search.finished(params)) finish(search.result()) else null
            } catch (failure: Throwable) {
                failure.suppressing { close() }
                throw failure
            } finally {
                if (!chargeUpFront) {
                    val actual = saturatedAdd(
                        telemetry.bootstrapLsMoves + telemetry.outerAllowance - before,
                        ceil(cpWork * instructionsPerWork).toLong(),
                    )
                    charge(minOf(sliceInstructions, actual))
                }
            }
        }

        private fun advanceNeighborhood(
            search: NeighborhoodSearch,
            token: ExecutionControl,
            remainingInstructions: Long,
            remainingWork: Long,
            instructionsPerWork: Double,
            chargeUpFront: Boolean,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ) {
            var repairWork = remainingWork
            var repairInstructions = remainingInstructions
            val trackRepairDebt = chargeUpFront && token.workScheduled && repairWork >= 0L
            if (trackRepairDebt && ordinaryRepairDebt > 0L) {
                val repaid = minOf(ordinaryRepairDebt, repairWork)
                ordinaryRepairDebt -= repaid
                repairWork -= repaid
                repairInstructions = if (repairWork == 0L) {
                    0L
                } else {
                    minOf(repairInstructions, (repairWork * instructionsPerWork).toLong().coerceAtLeast(1L))
                }
                if (repairInstructions == 0L) return
            }
            val remaining = params.maxInstructions?.let {
                (it - telemetry.outerAllowance).coerceAtLeast(0L)
            } ?: Long.MAX_VALUE
            val outerBefore = telemetry.outerAllowance
            search.advance(
                params.copy(cancellation = token, maxInstructions = minOf(repairInstructions, remaining)),
                { onIncumbent(it.copy(stats = stats)) }, repairWork, instructionsPerWork,
            )
            if (trackRepairDebt) {
                val spentInstructions = (telemetry.outerAllowance - outerBefore).coerceAtLeast(0L)
                if (spentInstructions > repairInstructions) {
                    val overshootWork = ((spentInstructions - repairInstructions) / instructionsPerWork)
                        .toLong().coerceAtLeast(1L)
                    ordinaryRepairDebt = saturatedAdd(ordinaryRepairDebt, overshootWork)
                }
            }
        }

        private fun bootstrapCp(
            token: ExecutionControl,
            sliceWork: Long,
            chargeUpFront: Boolean,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): Long {
            seeds.acquire(null, token)?.let { acceptBootstrap(it, token, onIncumbent) }
            if (neighborhood != null || cpFinished) return 0L
            val cpToken = token.shorten(ALNS_BT_BOOTSTRAP_FRACTION) or ExecutionControl { neighborhood != null }
            val started = TimeSource.Monotonic.markNow()
            val bounded = sliceWork >= 0L
            val workBefore = if (bounded) cpBootstrap?.work ?: 0L else 0L
            try {
                val engine = checkNotNull(backtrack)
                val bp = (backtrackParams ?: BacktrackParams()).withAssumptions(params.assumptions)
                    .copy(maxDecisions = ALNS_BOOTSTRAP_DECISIONS).withCancellation(cpToken)
                if (!cpAttempted) {
                    cpAttempted = true
                    cpBootstrap = try {
                        (engine as? ResumableOptimizer<BacktrackParams>)?.resumable(objective, bp)
                    } catch (interrupted: SearchInitializationCancelled) {
                        if (scored == null) throw interrupted
                        // A scored search sets its root up in one step, so a slice that ended there is retried.
                        cpAttempted = false
                        return 0L
                    }
                }
                val handle = cpBootstrap
                val result = if (handle == null) {
                    engine.minimize(objective, bp).also {
                        scored?.hold(it)
                        telemetry.bootstrapCpNodes += it.stats.search.nodes.sum.toLong()
                    }
                } else {
                    handle.runSlice(cpToken, Long.MAX_VALUE, if (bounded) sliceWork else -1L) {
                        acceptBootstrap(it.sample, token, onIncumbent)
                    }
                }
                result?.assignment?.let { acceptBootstrap(it, token, onIncumbent) }
                cpFinished = result != null
                if (!bounded || handle == null) return 0L
                // When the caller charged the offer up front, settle atomic excess and later repayment once.
                val repaid = if (chargeUpFront) {
                    minOf(cpBootstrapDebt, (handle as? SliceWorkAccounting)?.repaidWork ?: 0L)
                } else {
                    0L
                }
                val spent = saturatedAdd(handle.work - workBefore, repaid)
                if (chargeUpFront) {
                    cpBootstrapDebt = saturatedAdd(cpBootstrapDebt - repaid, (spent - sliceWork).coerceAtLeast(0L))
                }
                return spent
            } finally {
                observeBootstrapWork()
                telemetry.bootstrapCpMillis += started.elapsedNow().inWholeMilliseconds
            }
        }

        private fun bootstrapLs(
            token: ExecutionControl,
            sliceInstructions: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ) {
            val lsToken = token or ExecutionControl { neighborhood != null }
            val started = TimeSource.Monotonic.markNow()
            try {
                val lp = params.withCancellation(lsToken)
                if (!lsAttempted) {
                    lsAttempted = true
                    lsBootstrap = session?.resumable(objective, lp)
                        ?: (inner as? ResumableOptimizer<LocalSearchParams>)?.resumable(objective, lp)
                }
                val handle = lsBootstrap
                val result = when (handle) {
                    is InstructionSlicedSearch ->
                        handle.runSlice(SliceAllowance(lsToken, Long.MAX_VALUE, instructions = sliceInstructions)) {
                            acceptBootstrap(it.sample, token, onIncumbent)
                        }
                    null -> {
                        val bounded = lp.copy(
                            maxInstructions = minOf(lp.maxInstructions ?: Long.MAX_VALUE, sliceInstructions),
                        )
                        val cold = session?.minimize(objective, bounded) ?: inner.minimize(objective, bounded)
                        scored?.hold(cold)
                        bootstrapStats = cold.stats
                        telemetry.bootstrapLsMoves += cold.stats.ls.moves.sum.toLong()
                        cold
                    }
                    else -> handle.runSlice(
                        lsToken, Long.MAX_VALUE,
                        if (sliceInstructions == Long.MAX_VALUE) -1L else
                            ceil(sliceInstructions / LS_INSTRUCTIONS_PER_WORK).toLong(),
                    ) { acceptBootstrap(it.sample, token, onIncumbent) }
                }
                result?.assignment?.let { acceptBootstrap(it, token, onIncumbent) }
                lsFinished = result != null
            } finally {
                observeBootstrapWork()
                telemetry.bootstrapLsMillis += started.elapsedNow().inWholeMilliseconds
            }
        }

        private fun acceptBootstrap(
            sample: Sample,
            cancellation: ExecutionControl,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ) {
            observeBootstrapWork()
            val search = neighborhood
            if (search == null) {
                val exact = weighted?.let { it.objective.evaluateExact(sample, cancellation) ?: return }
                neighborhood = NeighborhoodSearch(objective, params, sample, telemetry, seeds, exact, cancellation)
                onIncumbent(checkNotNull(neighborhood).result().copy(stats = stats))
            } else if (search.adopt(sample, cancellation = cancellation)) {
                onIncumbent(search.result().copy(stats = stats))
            }
        }

        private fun observeBootstrapWork(
            cp: ResumableSearch? = cpBootstrap,
            ls: ResumableSearch? = lsBootstrap,
        ) {
            cp?.let { telemetry.bootstrapCpNodes = it.stats.search.nodes.sum.toLong() }
            ls?.let {
                bootstrapStats = it.stats
                telemetry.bootstrapLsMoves = bootstrapStats.ls.moves.sum.toLong()
            }
        }

        private fun charge(instructions: Long) {
            chargedInstructions += minOf(instructions, Long.MAX_VALUE - chargedInstructions)
        }

        private fun finish(result: MinimizeResult): MinimizeResult {
            val completed = result.withStats(stats).withSourceSemantics(problem.semantics)
            verdict = completed
            close()
            return completed
        }

        private fun releaseBootstrap(): List<ResumableSearch?> {
            val searches = listOf(cpBootstrap, lsBootstrap)
            cpBootstrap = null
            lsBootstrap = null
            return searches
        }

        private fun closeCpBootstrap() {
            val cp = cpBootstrap ?: return
            cpBootstrap = null
            closeSearches(listOf(cp)) { observeBootstrapWork(cp, null) }
        }

        private fun closeBootstrap() {
            val bootstrap = releaseBootstrap()
            closeSearches(bootstrap) { observeBootstrapWork(bootstrap[0], bootstrap[1]) }
        }

        override fun close() {
            if (closed) return
            closed = true
            val bootstrap = releaseBootstrap()
            val searches = bootstrap + neighborhood
            neighborhood = null
            try {
                closeSearches(searches) { observeBootstrapWork(bootstrap[0], bootstrap[1]) }
            } finally {
                activeSearch = false
            }
        }
    }

    private fun closeSearches(searches: List<AutoCloseable?>, afterClose: () -> Unit = {}) =
        runAll({ searches.runAll { it?.close() } }, afterClose)

    private fun withTelemetry(result: MinimizeResult, telemetry: AlnsStats): MinimizeResult {
        val stats = result.stats.copy(alns = result.stats.alns.mergedWith(telemetry))
        return result.withStats(stats)
    }

    private class AlnsStatsSink {
        var bootstrapCpNodes = 0L
        var bootstrapLsMoves = 0L
        var repairCpNodes = 0L
        var repairLsMoves = 0L
        var outerAllowance = 0L
        var bootstrapCpMillis = 0L
        var bootstrapLsMillis = 0L
        var repairNanos = 0L
        var repairDebt = 0L

        fun snapshot() = AlnsStats(
            bootstrapCpNodes, bootstrapLsMoves, repairCpNodes, repairLsMoves, outerAllowance,
            bootstrapCpMillis, bootstrapLsMillis, repairNanos / 1_000_000,
        )
    }
}
