package com.eignex.klause.localsearch

import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.factor.objective.MutableObjectiveBound
import com.eignex.klause.factor.objective.objectiveSumIsWide
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.factor.objective.FloatObjectiveBoundInvariant
import com.eignex.klause.localsearch.factor.objective.ObjectiveBoundInvariant
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.search.HeldRealCompleter
import com.eignex.klause.solver.search.ResumableCandidateCompletion
import com.eignex.klause.solver.search.RootLpPoint
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.pollStop
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul
import kotlin.math.abs

// Per restart attempt the strategy fights to feasibility, then descends per its FeasibleDescent mode; the best
// feasible objective persists across restarts. `guide` scores moves; `objective` values every reported incumbent,
// through `scorer` when the walk knows the objective only by its score.
@Suppress("LongParameterList")
internal suspend fun SequenceScope<MinimizeResult?>.runMinimizeStream(
    engine: LocalSearchEngine,
    guide: Objective,
    objective: Objective,
    params: LocalSearchParams,
    effectiveAssumptions: Assumptions,
    warm: WarmState?,
    sink: SolveStatsSink,
    checkpoint: LocalSearchCheckpoint? = null,
    onFinished: () -> Unit = {},
    timing: LocalSearchPhaseTimer? = null,
    scorer: ObjectiveScorer? = null,
) = with(engine) {
    val state = newMinimizeState(guide, params, effectiveAssumptions, warm, checkpoint, timing, scorer)
    val scored = state.scoredGuide
    val holding = if (scored != null && completesByDefault(scorer)) {
        continuousSupport?.openHeldCompletion(problem, scored::heldReals, model.selection)
    } else null
    try {
        runMinimizeLoop(
            engine, state, holding, objective, params, effectiveAssumptions, warm, sink,
            checkpoint, onFinished, timing, scorer,
        )
    } finally {
        holding?.close()
    }
}

@Suppress("LongParameterList")
private suspend fun SequenceScope<MinimizeResult?>.runMinimizeLoop(
    engine: LocalSearchEngine,
    state: LocalSearchState,
    holding: HeldRealCompleter?,
    objective: Objective,
    params: LocalSearchParams,
    effectiveAssumptions: Assumptions,
    warm: WarmState?,
    sink: SolveStatsSink,
    checkpoint: LocalSearchCheckpoint?,
    onFinished: () -> Unit,
    timing: LocalSearchPhaseTimer?,
    scorer: ObjectiveScorer?,
) = with(engine) {
    val scored = state.scoredGuide
    val weighted = state.weightedScoring
    val completer: CandidateCompletion? = holding ?: completion
    // An infeasible start was never graded, so nothing is lost by moving its coordinates.
    val startCompleter = holding?.nearestCompletion() ?: completion
    val progress = LocalSearchProgress(state, params, null, sink, checkpoint)
    // An objective whose sum can pass the 64-bit range is scored from snapshots, which sum it exactly; the live
    // assignment's Long evaluation would wrap.
    val wideObjective = objective is LinearObjective && objective.isWideOver(state.rootDomains)

    var bestObj = Double.POSITIVE_INFINITY
    var bestSample: Sample? = null
    var bestWeightedCost: BigFraction? = null
    var bestCostInfeasible: Long = Long.MAX_VALUE
    var flipsSinceRestart = 0
    var totalFlips = 0L
    var restartCount = 0L
    var stallCount = 0L
    var bestFoundAtMs = -1L
    val maxFlips = moveCap(params)
    var cancelled = false
    var liveCompletion: Completion.Witness? = null

    // Publishes each improvement and, before a restart, adopts a fresher and better peer assignment as the
    // anchor. Skipped under assumption pins a foreign assignment may violate.
    val weightedObjective = objective as? PreparedWeightedClauseObjective
    val pooled = PooledIncumbents(
        exchange = params.pooledIncumbents,
        importEnabled = effectiveAssumptions.isEmpty && effectiveAssumptions.deductions.isEmpty,
        evaluate = { sample ->
            when {
                weightedObjective != null ->
                    weightedObjective.objective.evaluateExact(sample, params.cancellation)?.toDouble()
                        ?: Double.POSITIVE_INFINITY
                scorer == null -> objective.evaluate(sample)
                else -> scorer.incumbentScore(sample) ?: Double.POSITIVE_INFINITY
            }
        },
        timing = timing,
        extend = weightedObjective?.extendPooled?.let { f -> { sample -> f(sample, params.cancellation) } },
        project = weightedObjective?.projectPooled?.let { f -> { sample -> f(sample, params.cancellation) } },
    )

    // Restart policies require a feasible anchor; residual violation cannot certify one.
    fun restartAnchor(): Sample? {
        pooled.poll(bestObj)?.let { (sample, obj) ->
            val exact = weightedObjective?.objective?.evaluateExact(sample, params.cancellation)
            if (weightedObjective == null || exact != null) {
                bestObj = obj
                bestSample = sample
                bestWeightedCost = exact
                scored?.incumbentScore = obj
            }
        }
        // A refused point that scores below the incumbent still marks the region worth searching.
        return scored?.refusedAnchor() ?: bestSample
    }

    // An optimize strategy, when set, drives both phases.
    val descentStrategy = optimizeStrategy
    val unified = descentStrategy != null
    // Read the ratchet handle once per stream; the feasible-incumbent hook uses this capture.
    val ratchetBound = objectiveBound
    // The cost==0 branch dispatches on this exhaustively, so an arm always optimizes the way it declared.
    val feasibleStrategy = descentStrategy ?: strategy
    val feasibleMode = feasibleStrategy.feasibleDescent
    val feasibleResampleCap = feasibleStrategy.feasibleResampleCap
    var feasibleMisses = 0
    // Completed points in a row that moved off the walk's point without beating the incumbent. The walk can pick the
    // same move again from each, so they spend the resample allowance too.
    var completionMisses = 0
    val window = CancellationWindow(sink)
    var nextMoveCompletion = 0L
    var bestCompletionCost = Long.MAX_VALUE
    var completionDelay = 0L
    val unboundedEmpty = problem.numBoolVars == 0 && problem.numIntVars == 0 && problem.numRealVars == 0 &&
        maxFlips == Long.MAX_VALUE && checkpoint == null
    val completesStarts = completer != null && problem.numRealVars > 0
    var checkInitialCompletion = completesStarts
    // Before an incumbent, the model, assumptions and objective bound stay fixed within this run.
    var lastInitialCompletion: Sample? = null
    var seededRootLpPoint: RootLpPoint? = null
    val revertValues = LongArrayList()

    fun freshRootLpSeed(anchor: Sample?): RootLpPoint? {
        if (anchor != null) return null
        val point = sharedRootLpPoint?.latest() ?: return null
        if (point === seededRootLpPoint) return null
        seededRootLpPoint = point
        return point
    }

    var partialWeights = false
    fun reportProgress() {
        progress.optimization(
            totalFlips, restartCount, stallCount, bestObj, bestSample != null,
            bestCostInfeasible, bestFoundAtMs, checkpoint,
        )
        if (!partialWeights) warm?.captureFrom(state)
    }

    // A walk with a checkpoint waits a cancellation out; any other ends.
    suspend fun SequenceScope<MinimizeResult?>.awaitResumption() {
        do {
            if (checkpoint == null) {
                cancelled = true
                return
            }
            reportProgress()
            yield(null)
        } while (params.cancellation())
    }

    // A suspended pass owns its smoothing draw and its partially updated weights.
    suspend fun SequenceScope<MinimizeResult?>.pauseWeights(): Boolean {
        partialWeights = true
        awaitResumption()
        if (cancelled || params.nodeBudget?.allowance?.movesLeft() == 0L) return false
        partialWeights = false
        return true
    }

    suspend fun SequenceScope<MinimizeResult?>.pickMove(strategy: SourceDrivenStrategy): Move? {
        return timing.inPhase("selection") {
            strategy.pickMove(state, params.cancellation) {
                if (params.cancellation.pollStop(LOCAL_SEARCH_OPERATION_BATCH) && !pauseWeights()) return null
            }
        }
    }

    suspend fun SequenceScope<MinimizeResult?>.prepareWeightedCost(): Boolean {
        val scorer = weighted ?: return true
        if (scorer.isValid) return true
        for (completed in scorer.prepareCost()) {
            scorer.charge(completed)
            while (checkpoint != null && (params.cancellation() || checkpoint.shouldPause(totalFlips))) {
                reportProgress()
                yield(null)
            }
            if (params.cancellation()) {
                cancelled = true
                return false
            }
        }
        return true
    }

    // A restart consumes one unit of the move allowance, as an applied move does.
    suspend fun SequenceScope<MinimizeResult?>.restartWalk() {
        val anchor = restartAnchor()
        restartAndRepair(state, anchor, params, checkpoint, ::reportProgress, freshRootLpSeed(anchor))
        checkInitialCompletion = bestSample == null && completesStarts
        if (bestSample != null) {
            completionDelay = 0L
            bestCompletionCost = Long.MAX_VALUE
        }
        restartCount++
        flipsSinceRestart = 0
        totalFlips++
    }

    while (totalFlips < maxFlips) {
        progress.observeResidual()
        while (checkpoint?.shouldPause(totalFlips) == true) {
            reportProgress()
            yield(null)
            window.expire()
        }
        if (liveCompletion == null && params.nodeBudget?.allowance?.movesLeft() == 0L) break
        if (window.isDue()) {
            if (params.cancellation()) awaitResumption()
            if (cancelled || (liveCompletion == null && params.nodeBudget?.allowance?.movesLeft() == 0L)) break
            window.open()
        }
        if (checkInitialCompletion && totalFlips >= nextMoveCompletion) {
            checkInitialCompletion = false
            val candidate = if (state.cost != 0L && state.intValuesInDomain(checkpoint)) {
                state.completionCandidate(checkpoint)
            } else null
            if (candidate != null) {
                val repeated = lastInitialCompletion?.let {
                    checkpoint?.charge(problem.numBoolVars.toLong() + problem.numIntVars)
                    candidate.hammingDistanceTo(it) == 0
                } == true
                if (params.cancellation()) {
                    checkInitialCompletion = checkpoint != null
                    window.expire()
                    continue
                }
                if (repeated) continue
                if (params.nodeBudget?.allowance?.movesLeft() == 0L) continue
                val before = totalFlips
                val decided = decide(
                    engine, state, candidate, params.cancellation, sink.ls, checkpoint, totalFlips,
                    ::reportProgress, startCompleter,
                ) { work ->
                    totalFlips = saturatedAdd(totalFlips, work)
                    progress.charge(totalFlips)
                }
                if (decided is Completion.Witness) {
                    liveCompletion = decided
                    lastInitialCompletion = null
                }
                if (params.cancellation()) {
                    checkInitialCompletion = checkpoint != null && liveCompletion == null
                    window.expire()
                    continue
                }
                // An undecided LP leaves the sole continuous leaf eligible after the repair interval.
                lastInitialCompletion = candidate.takeIf {
                    decided is Completion.Refuted ||
                        (decided is Completion.Undecided && (problem.numBoolVars > 0 || problem.numIntVars > 0))
                }
                if (decided !is Completion.Witness) {
                    val work = (totalFlips - before).coerceAtLeast(1L)
                    val multiplier = (1L + state.violated.size.toLong() / state.tuning.infeasibleCompletionViolatedStep)
                        .coerceAtMost(state.tuning.infeasibleCompletionMaxMultiplier)
                    val baseDelay = saturatedMul(work, multiplier)
                    val substantiallyImproved = state.cost <= bestCompletionCost / 2L
                    // Back off exponentially across consecutive refuted probes until violation drops substantially;
                    // restarts before the first witness keep the accumulated delay so LP refutations cannot thrash
                    // repair moves.
                    completionDelay = if (completionDelay > 0L && before >= nextMoveCompletion &&
                        !substantiallyImproved
                    ) {
                        maxOf(baseDelay, saturatedAdd(completionDelay, completionDelay))
                    } else {
                        bestCompletionCost = minOf(bestCompletionCost, state.cost)
                        baseDelay
                    }
                    nextMoveCompletion = saturatedAdd(totalFlips, completionDelay)
                }
                if (liveCompletion == null && totalFlips >= maxFlips) continue
            }
        }
        if ((state.cost == 0L && state.intValuesInDomain()) || liveCompletion != null) {
            // Each descent step is O(numVars); the once-per-LS_CANCEL_CHECK_INTERVAL throttle above
            // is too coarse to keep the optimize phase deadline-responsive. One extra poll per
            // descent step is negligible against the step's own cost.
            if (params.cancellation()) awaitResumption()
            if (cancelled || (liveCompletion == null && params.nodeBudget?.allowance?.movesLeft() == 0L)) break
            // Score the live assignment without copying it; the snapshot is taken only on a strict
            // improvement, so the steady state allocates nothing per iteration.
            if (completer != null && liveCompletion == null) {
                state.refreshRealRows()
                if (state.cost != 0L) {
                    totalFlips++
                    continue
                }
            }
            val startWitness = liveCompletion
            liveCompletion = null
            val valuesSnapshot = scored == null && (completer != null || wideObjective)
            val liveSnapshot = if (weighted == null && startWitness == null && valuesSnapshot) {
                state.assignment.snapshot()
            } else null
            var obj = if (weighted != null) {
                if (!prepareWeightedCost()) break
                weighted.evaluate(state.assignment)
            } else if (scored != null) {
                if (startWitness != null) scored.evaluate(startWitness.sample) else scored.currentScore()
            } else if (startWitness != null) {
                objective.evaluate(startWitness.sample)
            } else if (liveSnapshot != null) {
                objective.evaluate(liveSnapshot)
            } else {
                objective.evaluate(state.assignment)
            }
            val currentBest = bestSample
            val weightedExactImprovement = weighted != null && obj == bestObj && obj >= MAX_EXACT_INTEGER_DOUBLE &&
                bestWeightedCost?.let { weighted.exactCost() < it } == true
            val tieSnapshot = linearExactTieImprovement(
                weighted == null && startWitness == null,
                objective,
                state,
                liveSnapshot,
                currentBest,
                obj,
                bestObj,
            )
            val exactLinearImprovement = tieSnapshot != null
            if ((startWitness != null || obj < bestObj || weightedExactImprovement || exactLinearImprovement) &&
                scored?.isRefused() != true && state.intValuesInDomain()
            ) {
                val decided = startWitness ?: decide(
                    engine,
                    state,
                    tieSnapshot ?: liveSnapshot ?: state.assignment.snapshot(),
                    params.cancellation,
                    sink.ls,
                    checkpoint,
                    totalFlips,
                    ::reportProgress,
                    completer,
                ) { work -> totalFlips = saturatedAdd(totalFlips, work) }
                if (decided !is Completion.Witness) {
                    if (checkpoint != null && decided is Completion.Undecided && params.cancellation()) {
                        reportProgress()
                        yield(null)
                        window.expire()
                        continue
                    }
                    if (unboundedEmpty) break
                    restartWalk()
                    continue
                }
                val solution = decided.sample
                val moved = completer != null && adoptReals(state, solution)
                val solved = if (scorer != null) scorer.incumbentScore(solution) ?: Double.POSITIVE_INFINITY
                else if (completer != null || wideObjective) objective.evaluate(solution)
                else obj
                val improves = if (weightedExactImprovement) {
                    true
                } else {
                    linearImproves(objective, solution, bestSample, solved, bestObj, completer != null || wideObjective)
                }
                if (improves) {
                    completionMisses = 0
                    bestObj = solved
                    bestSample = solution
                    bestWeightedCost = weighted?.exactCost()
                    scored?.incumbentScore = solved
                    bestFoundAtMs = sink.elapsedMs()
                    params.onEvent?.invoke(SearchEvent.Incumbent(solved))
                    pooled.publish(solution, solved)
                    reportProgress()
                    yield(MinimizeResult.BestFound(solution, solved, TerminationReason.BudgetExhausted))
                    if (unboundedEmpty) break
                    if (scorer == null && objective is LinearObjective &&
                        completer is ResumableCandidateCompletion &&
                        completer.repeatsLinearLeaf(objective)
                    ) break
                    window.expire()
                    continue
                }
                if (scored != null) {
                    // The walk stands on the completed point, which can score differently from the point graded.
                    obj = scored.currentScore()
                    scored.refuse(solution, obj)
                    if (moved) completionMisses++
                }
            }
            if (totalFlips >= maxFlips || unboundedEmpty || params.nodeBudget?.allowance?.movesLeft() == 0L) break
            val completionsSpent = completionMisses > feasibleResampleCap
            if (state.cost != 0L && !completionsSpent) continue
            when (feasibleMode) {
                // The objective is an appended `objective ≤ incumbent` factor; cost 0 means it holds, so tighten
                // the bound below this incumbent, reconcile only that factor and return to the feasibility fight.
                // Without a bound there is nothing to optimize, so restart.
                FeasibleDescent.RatchetAsConstraint -> {
                    if (ratchetBound != null) {
                        tightenRatchetBound(state, ratchetBound, problem.numFactors - 1, obj)
                        totalFlips++
                        continue
                    }
                    restarts.onLocalOptimum(state, state.assignment.snapshot(), obj)
                    restartWalk()
                    stallCount++
                    continue
                }

                // The strategy's own pickMove owns the feasible walk. Best-feasible is snapshotted above, so
                // wandering never loses the incumbent; a feasibility-breaking pick is reverted and retried, and
                // misses spend the resample allowance.
                FeasibleDescent.SelfOwned -> {
                    val m = if (completionsSpent) null else pickMove(feasibleStrategy)
                    if (cancelled || params.nodeBudget?.allowance?.movesLeft() == 0L) break
                    totalFlips += state.proposalWork
                    state.proposalWork = 0L
                    if (m != null) {
                        feasibleMisses = 0
                        applyFeasibleWithRevert(state, m, revertValues, timing)
                        flipsSinceRestart++
                        totalFlips++
                        continue
                    }
                    if (params.cancellation() || totalFlips >= maxFlips ||
                        params.nodeBudget?.allowance?.movesLeft() == 0L ||
                        checkpoint?.shouldPause(totalFlips) == true
                    ) {
                        window.expire()
                        continue
                    }
                    if (!completionsSpent && feasibleMisses < feasibleResampleCap) {
                        feasibleMisses++
                        flipsSinceRestart++
                        totalFlips++
                        continue
                    }
                    feasibleMisses = 0
                    completionMisses = 0
                    restarts.onLocalOptimum(state, state.assignment.snapshot(), obj)
                    restartWalk()
                    stallCount++
                    continue
                }
            }
        }
        if (restarts.shouldRestart(flipsSinceRestart)) {
            restartWalk()
            continue
        }
        if (weighted != null && !weighted.isValid && state.shaping.shapingLambda != 0.0) {
            if (!prepareWeightedCost()) break
        }
        val activeStrategy = if (unified) descentStrategy else strategy
        val move = pickMove(activeStrategy)
        if (cancelled || params.nodeBudget?.allowance?.movesLeft() == 0L) break
        if (move == null) {
            if (params.cancellation()) {
                window.expire()
                continue
            }
            if (unboundedEmpty) break
            val escalated = activeStrategy.escalateLocalMinimum(state) {
                if (params.cancellation.pollStop(LOCAL_SEARCH_OPERATION_BATCH) && !pauseWeights()) break
            }
            if (escalated) {
                stallCount++
                flipsSinceRestart++
                totalFlips++
                progress.charge(totalFlips)
                sink.ls.recordWork(moves = totalFlips, restarts = restartCount, stalls = stallCount)
                continue
            }
            restartWalk()
            continue
        }
        applyMoveSteps(state, move, params, checkpoint, timing) {
            progress.charge(totalFlips)
            progress.publishResidual()
            sink.ls.recordWork(moves = totalFlips, restarts = restartCount, stalls = stallCount)
        }
        checkInitialCompletion = bestSample == null && completesStarts
        if (state.cost in 1 until bestCostInfeasible) {
            bestCostInfeasible = state.cost
        }
        flipsSinceRestart++
        totalFlips++
    }
    reportProgress()
    val reason = if (cancelled) TerminationReason.Cancelled else TerminationReason.BudgetExhausted
    sink.stop()
    sink.timedOut = reason == TerminationReason.BudgetExhausted
    sink.ls.recordWork(moves = totalFlips, restarts = restartCount, stalls = stallCount)
    progress.charge(totalFlips)
    // Feasible incumbent → violation 0 at bestObj; else carry the lowest residual cost reached.
    // Long.MAX_VALUE means we never improved on the initial assignment, so leave violation NaN.
    if (bestSample != null) {
        sink.ls.recordIncumbent(objective = bestObj, violation = 0.0, foundAtMs = bestFoundAtMs)
    } else if (bestCostInfeasible != Long.MAX_VALUE) {
        sink.ls.recordIncumbent(
            objective = Double.NaN,
            violation = bestCostInfeasible.toDouble(),
            foundAtMs = -1L,
        )
    }
    onFinished()
    yield(
        if (bestSample != null) {
            MinimizeResult.BestFound(bestSample, bestObj, reason, sink.snapshot())
        } else {
            MinimizeResult.Unknown(reason, sink.snapshot())
        },
    )
}

// Applies a candidate move on a feasible state and reverts only its touched coordinates if feasibility breaks,
// avoiding a full assignment snapshot on every move.
private fun applyFeasibleWithRevert(
    state: LocalSearchState,
    move: Move,
    revertValues: LongArrayList,
    timing: LocalSearchPhaseTimer?,
) {
    val costBefore = state.cost
    if (costBefore == 0L) {
        revertValues.clear()
        saveMoveValues(state, move, revertValues)
    }
    timing.inPhase("application") {
        state.apply(move)
        if (costBefore == 0L && state.cost != 0L) revertMove(state, move, revertValues, revertValues.size)
    }
}

private fun saveMoveValues(state: LocalSearchState, move: Move, out: LongArrayList) {
    when (move) {
        is Move.BoolFlip -> Unit
        is Move.IntSet -> out.add(state.assignment.intValue(move.varId))
        is Move.RealSet -> out.add(state.assignment.realValue(move.varId).toRawBits())
        is Move.Compound -> for (part in move.parts) saveMoveValues(state, part, out)
    }
}

private fun revertMove(state: LocalSearchState, move: Move, saved: LongArrayList, end: Int): Int =
    when (move) {
        is Move.BoolFlip -> {
            state.apply(move)
            end
        }

        is Move.IntSet -> {
            val next = end - 1
            val old = saved[next]
            if (old != state.assignment.intValue(move.varId)) state.apply(Move.IntSet(move.varId, old))
            next
        }

        is Move.RealSet -> {
            val next = end - 1
            val oldBits = saved[next]
            if (oldBits != state.assignment.realValue(move.varId).toRawBits()) {
                state.apply(Move.RealSet(move.varId, Double.fromBits(oldBits)))
            }
            next
        }

        is Move.Compound -> {
            // Revert in reverse order so each part sees the post-apply state of the ones after it.
            var cursor = end
            for (i in move.parts.lastIndex downTo 0) {
                cursor = revertMove(state, move.parts[i], saved, cursor)
            }
            cursor
        }
    }

// Whether this objective's integer sum can pass the 64-bit range over `domains`.
private fun LinearObjective.isWideOver(domains: Array<IntDomain>): Boolean {
    val n = minOf(intCoefficients.size, domains.size)
    return objectiveSumIsWide(boolWeights, IntArray(n) { it }, intCoefficients.copyOf(n), domains, constant)
}

private fun hasSameCoordinates(a: Sample, b: Sample): Boolean {
    if (a.hammingDistanceTo(b) != 0) return false
    val n = a.numRealVars
    if (n != b.numRealVars) return false
    for (r in 0 until n) {
        if (a.approximateRealValue(r).toRawBits() != b.approximateRealValue(r).toRawBits()) return false
    }
    return true
}

private fun tightenRatchetBound(
    state: LocalSearchState,
    bound: MutableObjectiveBound,
    boundFactorId: Int,
    objectiveValue: Double,
) {
    state.reevaluateFactor(boundFactorId) {
        when (val invariant = state.factors[boundFactorId]) {
            is ObjectiveBoundInvariant -> bound.tightenBelowSum(state.longPayload[boundFactorId])
            is FloatObjectiveBoundInvariant ->
                bound.tightenBelowRealSum(invariant.currentSum(state, boundFactorId), objectiveValue)
            else -> bound.tightenBelow(objectiveValue)
        }
    }
}

@Suppress("LongParameterList")
private fun linearExactTieImprovement(
    eligible: Boolean,
    objective: Objective,
    state: LocalSearchState,
    liveSnapshot: Sample?,
    incumbent: Sample?,
    score: Double,
    incumbentScore: Double,
): Sample? {
    if (!eligible || objective !is LinearObjective || incumbent == null) return null
    if (score != incumbentScore || abs(score) < MAX_EXACT_INTEGER_DOUBLE) return null
    if (incumbent.symbolicReals != null || incumbent.algebraicReals != null) return null
    val candidate = liveSnapshot ?: state.assignment.snapshot()
    if (hasSameCoordinates(candidate, incumbent)) return null
    return candidate.takeIf { objective.evaluateExact(it) < objective.evaluateExact(incumbent) }
}

@Suppress("LongParameterList")
private fun linearImproves(
    objective: Objective,
    candidate: Sample,
    incumbent: Sample?,
    candidateScore: Double,
    incumbentScore: Double,
    exactAlways: Boolean,
): Boolean {
    if (objective is LinearObjective && incumbent != null &&
        (exactAlways || (candidateScore == incumbentScore && abs(candidateScore) >= MAX_EXACT_INTEGER_DOUBLE)) &&
        candidate.symbolicReals == null && candidate.algebraicReals == null &&
        incumbent.symbolicReals == null && incumbent.algebraicReals == null
    ) {
        return objective.evaluateExact(candidate) < objective.evaluateExact(incumbent)
    }
    return candidateScore < incumbentScore
}
