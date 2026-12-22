package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.localsearch.AcceptanceCriterion
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSession
import com.eignex.klause.localsearch.RepairEndpoint
import com.eignex.klause.localsearch.RepairTrace
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.IncumbentBootstrapSearch
import com.eignex.klause.solver.InstructionSlicedSearch
import com.eignex.klause.solver.Optimizer
import com.eignex.klause.solver.RepairSearch
import com.eignex.klause.solver.ResumableOptimizer
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.ResumableSolver
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SearchInitializationCancelled
import com.eignex.klause.solver.SliceWorkAccounting
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.lifetimeCancellation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScore
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.result.AlnsStats
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.checkPointRestrictions
import com.eignex.klause.solver.validation.finiteWitnessVerifier
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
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
// both bandits are rewarded by whether the repair beat the global best, was accepted, or was rejected. Rewards
// reach the bandits unchanged, so a bandit expecting Bernoulli probabilities needs rewards in `[0, 1]`.
//
// `LocalSearchParams.maxInstructions` also bounds the outer loop: each iteration is charged `flipsPerIteration`
// units whatever its repair spent, and the last iteration's `maxFlips` is clipped to the remaining budget. A
// resumable run retains paused bootstraps and releases the terminal CP bootstrap before local fallback. Once an
// incumbent is available, it retains the incumbent, acceptance policy and CP repair session across slices.
internal class Alns(
    val inner: Optimizer<LocalSearchParams>,
    val destroyOperators: List<DestroyOperator> = DestroyOperator.Defaults,
    val repairOperators: List<RepairOperator> = RepairOperator.Defaults,
    val acceptance: AcceptanceCriterion = AcceptanceCriterion.Improving,
    // A simulated-annealing temperature is only meaningful relative to the objective's magnitude, so the
    // criterion can be built from the initial incumbent's objective.
    val acceptanceFor: ((initialObjective: Double) -> AcceptanceCriterion)? = null,
    // Each iteration draws the destroyed fraction of the variables uniformly from this range, alternating small
    // refining neighbourhoods with large diversifying ones.
    val minDestroyFraction: Double = 0.1,
    val maxDestroyFraction: Double = 0.4,
    val maxIterations: Int = 50,
    val flipsPerIteration: Long = 1_000L,
    val newBestReward: Double = 3.0,
    val acceptedReward: Double = 1.0,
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
    private val connectedRepairLp: LpConfig? = null,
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
    override fun enumerate(params: LocalSearchParams) = inner.enumerate(params)

    private val _iterationLog: MutableList<IterationRecord> = mutableListOf()

    // For tests and debugging; not part of the Optimizer contract.
    val iterationLog: List<IterationRecord> get() = _iterationLog

    data class IterationRecord(
        val destroyIdx: Int,
        val repairIdx: Int,
        val freedCount: Int,
        val incumbentObjective: Double,
        val newObjective: Double,
        val accepted: Boolean,
        val newBest: Boolean,
    )

    internal var incumbentToleranceCheck: ((Sample) -> Boolean)? = backtrackParams?.toleranceCheck
    internal var repairTrace: RepairTrace? = null

    private var activeSearch = false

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
                val point = fresh.assignment
                if (point !== current && point.numBoolVars == problem.numBoolVars &&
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
            val checked = finiteWitnessVerifier(problem, null, assumptions, cancellation, toleranceCheck)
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

        fun publish(sample: Sample, value: Double) {
            val target = exchange ?: return
            if (target.current()?.assignment !== sample) target.offer(sample, value)
        }
    }

    // The score of sample: one it holds is not computed again.
    private fun scoreOf(objective: Objective, sample: Sample): ObjectiveScore =
        scored?.score(sample) ?: ObjectiveScore.binary64(objective.evaluate(sample))

    // Minimizes a linear objective, or the score this ALNS was built for, valuing every point it holds, returns or
    // shares by it.
    override fun minimize(objective: Objective, params: LocalSearchParams): MinimizeResult =
        minimizeRun(searchedObjective(objective), params).withSourceSemantics(problem.semantics)

    @Suppress("TooGenericExceptionCaught", "ThrowingExceptionFromFinally")
    private fun minimizeRun(objective: Objective, params: LocalSearchParams): MinimizeResult {
        check(!activeSearch) { "an ALNS handle is active" }
        _iterationLog.clear()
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
            try {
                search.close()
            } catch (closeFailure: Throwable) {
                primaryFailure?.addSuppressed(closeFailure) ?: throw closeFailure
            }
        }
    }

    override fun resumable(objective: Objective, params: LocalSearchParams): ResumableSearch {
        val searched = searchedObjective(objective)
        check(!activeSearch) { "an ALNS handle is active" }
        _iterationLog.clear()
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
    ) : AutoCloseable {
        var bestSample = initialSample
            private set
        private var bestScore = initialCost?.let(ObjectiveScore::exact) ?: scoreOf(objective, initialSample)
        val bestObj: Double get() = bestScore.value
        private var incumbent = bestSample
        private var incumbentScore = bestScore
        private val acceptancePolicy = acceptanceFor?.invoke(bestObj) ?: acceptance
        private var repairSearch: RepairSearch? = null
        private var connectedWorkRemainder = 0L
        private val connected = connectedRepairLp?.let { lp ->
            val solver = backtrack as? BacktrackSolver ?: return@let null
            val params = backtrackParams ?: return@let null
            val linear = objective as? LinearObjective ?: return@let null
            ConnectedDiffnRepair(solver, linear, params, lp)
        }
        private var tracedRepair: RepairTrace.Attempt? = null
        private var repairOpened = false
        private var closed = false
        private var currentCancellation = params.cancellation
        private val repairCancellation = cancelledWhen({ currentCancellation.deadline() },
            { currentCancellation.workScheduled() },
            { currentCancellation.stopPolling }) {
            currentCancellation() || backtrackParams?.cancellation?.invoke() == true
        }
        private var iter = 0

        init {
            pooled.publish(bestSample, bestObj)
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
            incumbent = sample
            incumbentScore = bestScore
            if (publish) pooled.publish(sample, bestObj)
            return true
        }

        private fun improves(sample: Sample, exact: BigFraction?): Boolean = when {
            exact != null -> exact < checkNotNull(bestScore.exact)
            objective is LinearObjective -> objective.evaluateExact(sample) < objective.evaluateExact(bestSample)
            else -> scoreOf(objective, sample) < bestScore
        }

        fun finished(params: LocalSearchParams): Boolean =
            iter >= maxIterations ||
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
            if (instructionBudget != null && instructionsUsed >= instructionBudget) return result()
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

            while (iter < maxIterations) {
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
                val perIterParams = params.copy(
                    maxFlips = iterFlips,
                    randomSeed = if (params.randomSeed != null || params.cancellation.workScheduled()) {
                        rng.nextLong()
                    } else null,
                    // The iteration's allowance is charged below, whatever its repair spends.
                    nodeBudget = null,
                )
                // Charging the declared allowance up front, whatever the destroy or repair then does, keeps
                // counting deterministic, as LocalSearchSolver's counted restart does.
                instructionsUsed += iterFlips
                telemetry.outerAllowance += iterFlips
                nodeBudget?.allowance?.spendMoves(iterFlips)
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
                val destroyed = destroyOperators[destroyIdx]
                    .destroy(rng, inner.problem, incumbent, objective, destroyFraction,
                        params.assumptions, params.cancellation)
                val freed = if (params.cancellation()) null else {
                    RepairScope.effective(destroyed, params.assumptions, literalSweep, params.cancellation)
                }
                val attempt = repairTrace?.begin(
                    "alns:$destroyIdx:$repairIdx", params.randomSeed, incumbent, incumbent,
                    destroyed.bools, destroyed.ints, freed?.bools ?: intArrayOf(), freed?.ints ?: intArrayOf(),
                )
                tracedRepair = attempt
                if (attempt != null) {
                    attempt.scopeComplete = freed != null
                    val exact = bestScore.exact ?: (objective as? LinearObjective)?.takeIf { problem.numRealVars == 0 }
                        ?.evaluateExact(bestSample)
                    repairTrace?.recordBest(attempt, bestObj, bestSample, exact)
                }
                if (freed == null || params.cancellation()) {
                    repairTrace?.finish(attempt, RepairEndpoint.Censored)
                    iter++
                    break
                }
                if (freed.isEmpty) {
                    repairTrace?.finish(attempt, RepairEndpoint.Unresolved)
                    destroyBandit.update(destroyIdx, rejectedReward)
                    repairBandit.update(repairIdx, rejectedReward)
                    iter++
                    continue
                }

                val pinAssumptions = RepairScope.pins(inner.problem, incumbent, freed).mergedWith(params.assumptions)
                if (params.cancellation()) {
                    repairTrace?.finish(attempt, RepairEndpoint.Censored)
                    iter++
                    break
                }
                val context = RepairContext(
                    inner, perIterParams, objective, pinAssumptions, incumbent, freed, rng, session,
                    backtrack = backtrack, backtrackParams = backtrackParams,
                    repairSearch = repairSearch, bestObjective = bestScore.upperValue,
                    recordInnerWork = { nodes, moves ->
                        telemetry.repairCpNodes += nodes
                        telemetry.repairLsMoves += moves
                    },
                    recordRepairResult = if (scored == null && attempt == null) null else {
                        { result ->
                            scored?.hold(result)
                            attempt?.let { repairTrace?.recordResult(it, result) }
                        }
                    },
                    weightedObjective = weighted?.objective,
                    incumbentScore = incumbentScore.takeIf { scored != null },
                )
                val repairStarted = TimeSource.Monotonic.markNow()
                val repaired = repairOperators[repairIdx].repair(context)
                telemetry.repairNanos += repairStarted.elapsedNow().inWholeNanoseconds
                if (repaired == null) {
                    repairTrace?.finish(attempt, RepairEndpoint.Unresolved)
                    destroyBandit.update(destroyIdx, rejectedReward)
                    repairBandit.update(repairIdx, rejectedReward)
                    iter++
                    continue
                }
                val repairedExact = weighted?.let {
                    it.objective.evaluateExact(repaired, params.cancellation) ?: break
                }
                val repairedScore = repairedExact?.let(ObjectiveScore::exact) ?: scoreOf(objective, repaired)
                repairTrace?.record(attempt, "repaired", repaired)
                repairTrace?.finish(attempt, RepairEndpoint.Repaired)

                val isNewBest = improves(repaired, repairedExact)
                val accept = isNewBest || acceptancePolicy.accept(repairedScore.value, incumbentScore.value, rng)
                val reward = when {
                    isNewBest -> newBestReward
                    accept -> acceptedReward
                    else -> rejectedReward
                }
                destroyBandit.update(destroyIdx, reward)
                repairBandit.update(repairIdx, reward)
                _iterationLog.add(
                    IterationRecord(
                        destroyIdx,
                        repairIdx,
                        freed.bools.size + freed.ints.size,
                        incumbentScore.value,
                        repairedScore.value,
                        accept,
                        isNewBest,
                    ),
                )

                if (isNewBest) {
                    bestSample = repaired
                    bestScore = repairedScore
                    pooled.publish(repaired, repairedScore.value)
                }
                if (accept) {
                    incumbent = repaired
                    incumbentScore = repairedScore
                }
                if (isNewBest) {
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
            ?: (objective as? LinearObjective)?.let { (backtrack as? BacktrackSolver)?.openRepair(it, params) }

        private fun connectedOffer(
            params: LocalSearchParams,
            sliceWork: Long,
            instructionsPerWork: Double,
        ): Long {
            if (connected == null || connected.rejected) return 0L
            val slice = minOf((connectedInstructions(params) / instructionsPerWork).toLong(),
                if (sliceWork < 0L) Long.MAX_VALUE else sliceWork)
            if (slice == 0L || params.cancellation() || params.nodeBudget?.allowance?.movesLeft() == 0L) return 0L
            val fractional = slice % CONNECTED_SHARE + connectedWorkRemainder
            val work = slice / CONNECTED_SHARE + fractional / CONNECTED_SHARE
            connectedWorkRemainder = fractional % CONNECTED_SHARE
            return work
        }

        private fun connectedInstructions(params: LocalSearchParams): Long =
            params.maxInstructions?.takeUnless { it == Long.MAX_VALUE } ?: CONNECTED_INSTRUCTIONS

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
            val step = repair.advance(params.assumptions, params.cancellation.shorten(1.0 / CONNECTED_SHARE), work) {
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
            exactObjective = bestScore.exact.takeIf { scored != null },
        )

        override fun close() {
            if (closed) return
            closed = true
            repairTrace?.finish(tracedRepair, RepairEndpoint.Censored)
            tracedRepair = null
            closeSearches(listOf(repairSearch, connected))
        }
    }

    // A hybrid ALNS seeds with a budget-bounded complete solve, which reaches a first feasible fast on
    // feasibility-tight problems where local search may leave no incumbent at all. It takes a fraction of the run's
    // budget, with BOOTSTRAP_DECISIONS as the safeguard for a deadline-free run; otherwise local search seeds.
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
                base.withAssumptions(params.assumptions).copy(maxDecisions = BOOTSTRAP_DECISIONS)
                    .withCancellation(params.cancellation.shorten(BT_BOOTSTRAP_FRACTION)),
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
        private var lsFinished = false
        private var bootstrapStats = SolveStats.EMPTY
        private var neighborhood: NeighborhoodSearch? = null
        private var verdict: MinimizeResult? = null
        private var closed = false

        override var chargedInstructions = 0L
            private set
        override val auxiliaryWork: Long get() = saturatedAdd(cpBootstrapDebt, telemetry.repairDebt)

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
            global: ExecutionControl,
            sliceMillis: Long,
            sliceNodes: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = runInstructionSlice(
            global, sliceMillis,
            if (sliceNodes < 0L) Long.MAX_VALUE else ceil(sliceNodes * LS_INSTRUCTIONS_PER_WORK).toLong(),
            onIncumbent,
        )

        override fun runInstructionSlice(
            global: ExecutionControl,
            sliceMillis: Long,
            sliceInstructions: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = runScheduledSlice(
            global, sliceMillis, sliceInstructions, -1L, LS_INSTRUCTIONS_PER_WORK, onIncumbent,
        )

        override fun runScheduledSlice(
            global: ExecutionControl,
            sliceMillis: Long,
            sliceInstructions: Long,
            sliceWork: Long,
            instructionsPerWork: Double,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? {
            verdict?.let { return it }
            check(!closed) { "the ALNS handle is closed" }
            require(sliceInstructions >= 0L) { "slice instructions must be non-negative" }
            val token = if (sliceMillis == Long.MAX_VALUE) {
                params.cancellation.lifetimeCancellation() or global
            } else {
                params.cancellation.lifetimeCancellation() or global or ExecutionControl.after(sliceMillis.milliseconds)
            }
            if (sliceInstructions == 0L || token()) return null
            // Finite LNS segments are charged their offered scheduling allowance, independently of inner work.
            if (sliceInstructions != Long.MAX_VALUE) charge(sliceInstructions)
            val before = telemetry.bootstrapLsMoves + telemetry.outerAllowance
            try {
                if (token()) return null
                val cpWork = if (neighborhood == null) bootstrapCp(token, sliceWork, onIncumbent) else 0L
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
                val remaining = params.maxInstructions?.let {
                    (it - telemetry.outerAllowance).coerceAtLeast(0L)
                } ?: Long.MAX_VALUE
                search.advance(
                    params.copy(cancellation = token, maxInstructions = minOf(remainingInstructions, remaining)),
                    { onIncumbent(it.copy(stats = stats)) }, remainingWork, instructionsPerWork,
                )
                return if (search.finished(params)) finish(search.result()) else null
            } catch (failure: Throwable) {
                try {
                    close()
                } catch (closeFailure: Throwable) {
                    failure.addSuppressed(closeFailure)
                }
                throw failure
            } finally {
                if (sliceInstructions == Long.MAX_VALUE) {
                    charge(telemetry.bootstrapLsMoves + telemetry.outerAllowance - before)
                }
            }
        }

        private fun bootstrapCp(
            token: ExecutionControl,
            sliceWork: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): Long {
            seeds.acquire(null, token)?.let { acceptBootstrap(it, token, onIncumbent) }
            if (neighborhood != null || cpFinished) return 0L
            val cpToken = token.shorten(BT_BOOTSTRAP_FRACTION) or ExecutionControl { neighborhood != null }
            val started = TimeSource.Monotonic.markNow()
            val bounded = sliceWork >= 0L && token.workScheduled()
            val workBefore = if (bounded) cpBootstrap?.work ?: 0L else 0L
            try {
                val engine = checkNotNull(backtrack)
                val bp = (backtrackParams ?: BacktrackParams()).withAssumptions(params.assumptions)
                    .copy(maxDecisions = BOOTSTRAP_DECISIONS).withCancellation(cpToken)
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
                // The caller charged the offer up front. Settle atomic excess and later repayment once.
                val repaid = minOf(cpBootstrapDebt, (handle as? SliceWorkAccounting)?.repaidWork ?: 0L)
                val spent = saturatedAdd(handle.work - workBefore, repaid)
                cpBootstrapDebt = saturatedAdd(cpBootstrapDebt - repaid, (spent - sliceWork).coerceAtLeast(0L))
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
                        handle.runInstructionSlice(lsToken, Long.MAX_VALUE, sliceInstructions) {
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
                neighborhood = NeighborhoodSearch(objective, params, sample, telemetry, seeds, exact)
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
            val completed = withStats(result, stats).withSourceSemantics(problem.semantics)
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

    @Suppress("TooGenericExceptionCaught") // keep the primary error while releasing every retained search
    private fun closeSearches(searches: List<AutoCloseable?>, afterClose: () -> Unit = {}) {
        var failure: Throwable? = null
        for (search in searches) {
            try {
                search?.close()
            } catch (closeFailure: Throwable) {
                val primary = failure
                if (primary == null) failure = closeFailure else primary.addSuppressed(closeFailure)
            }
        }
        try {
            afterClose()
        } catch (observationFailure: Throwable) {
            val primary = failure
            if (primary == null) failure = observationFailure else primary.addSuppressed(observationFailure)
        }
        failure?.let { throw it }
    }

    private fun withTelemetry(result: MinimizeResult, telemetry: AlnsStats): MinimizeResult {
        val stats = result.stats.copy(alns = result.stats.alns.mergedWith(telemetry))
        return withStats(result, stats)
    }

    private fun withStats(result: MinimizeResult, stats: SolveStats): MinimizeResult = when (result) {
        is MinimizeResult.Optimal -> result.copy(stats = stats)
        is MinimizeResult.BestFound -> result.copy(stats = stats)
        is MinimizeResult.Unbounded -> result.copy(stats = stats)
        is MinimizeResult.Infeasible -> result.copy(stats = stats)
        is MinimizeResult.Unknown -> result.copy(stats = stats)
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

    private companion object {
        const val BT_BOOTSTRAP_FRACTION = 0.5

        // Bounds the bootstrap on a deadline-free run, where `shorten` cannot bound by time.
        const val BOOTSTRAP_DECISIONS = 50_000L
        const val CONNECTED_INSTRUCTIONS = 120_000L
        const val CONNECTED_SHARE = 4L
    }
}
