package com.eignex.klause.localsearch

import com.eignex.klause.factor.objective.objectiveSumIsWide
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.RootLpPoint
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScore
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.selectedFactorProjections
import com.eignex.util.numbers.BigFraction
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
    val weighted = state.weightedScoring
    val holding = if (scored != null && completesByDefault(scorer)) {
        HeldRealCompletion(problem, scored::heldReals, model.selection ?: problem.selectedFactorProjections())
    } else null
    val completer: CandidateCompletion? = holding ?: completion
    // An infeasible start was never graded, so nothing is lost by moving its coordinates.
    val startCompleter = holding?.let { CandidateCompletion(it::nearest) } ?: completion
    traceStart(state, params.initialAssignment, params.randomSeed, "initial-descent")
    val progress = LocalSearchProgress(state, params, warm, sink, checkpoint)
    // An objective whose sum can pass the 64-bit range is scored from snapshots, which sum it exactly; the live
    // assignment's Long evaluation would wrap.
    val wideObjective = objective is LinearObjective && objective.isWideOver(state.rootDomains)

    var bestScore = ObjectiveScore.NONE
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
    val pooled = PooledIncumbents(
        exchange = params.pooledIncumbents.takeIf { weighted == null },
        importEnabled = effectiveAssumptions.isEmpty,
        evaluate = {
            if (scorer == null) ObjectiveScore.binary64(objective.evaluate(it))
            else scorer.incumbentScore(it) ?: ObjectiveScore.NONE
        },
        timing = timing,
    )

    // Restart policies require a feasible anchor; residual violation cannot certify one.
    fun restartAnchor(): Sample? {
        pooled.poll(bestScore)?.let { (sample, score) ->
            bestScore = score
            bestSample = sample
            scored?.holdIncumbent(sample, score)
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
    val satisfyStrategy: SourceDrivenStrategy = if (unified) descentStrategy else strategy
    // Feed round stats to the unwrapped restart policy so an adaptive one is detected even when a
    // definitional-sweep wrapper stands in for shouldRestart/restart.
    val roundFeedback = LocalSearchEngine.RoundFeedback.of(satisfyStrategy, configuredRestart)
    var cancelCountdown = 0
    var lastCheckMs = 0L
    var nextMoveCompletion = 0L
    val unboundedEmpty = problem.numBoolVars == 0 && problem.numIntVars == 0 && problem.numRealVars == 0 &&
        maxFlips == Long.MAX_VALUE && checkpoint == null
    val completesStarts = completer != null && problem.numRealVars > 0
    var checkInitialCompletion = completesStarts
    // Before an incumbent, the model, assumptions and objective bound stay fixed within this run.
    var lastInitialCompletion: Sample? = null
    var seededRootLpPoint: RootLpPoint? = null

    fun freshRootLpSeed(anchor: Sample?): RootLpPoint? {
        if (anchor != null) return null
        val point = sharedRootLpPoint?.latest() ?: return null
        if (point === seededRootLpPoint) return null
        seededRootLpPoint = point
        return point
    }

    fun reportProgress() {
        progress.optimization(
            totalFlips, restartCount, stallCount, bestScore.value, bestSample != null,
            bestCostInfeasible, bestFoundAtMs, checkpoint,
        )
    }

    while (totalFlips < maxFlips) {
        progress.observeResidual()
        while (checkpoint?.shouldPause(totalFlips) == true) {
            reportProgress()
            yield(null)
            cancelCountdown = 0
        }
        if (params.nodeBudget?.allowance?.movesLeft() == 0L) break
        if (cancelCountdown-- <= 0) {
            while (params.cancellation()) {
                if (checkpoint != null) {
                    reportProgress()
                    yield(null)
                    continue
                }
                cancelled = true
                break
            }
            if (cancelled) break
            // Shrink the next poll window toward CANCEL_CHECK_TARGET_MS, so expensive move sources cannot overrun
            // the deadline by more than that.
            val nowMs = sink.elapsedMs()
            val gapMs = maxOf(nowMs - lastCheckMs, 1L)
            cancelCountdown = (
                LocalSearchEngine.CANCEL_CHECK_INTERVAL.toLong() *
                    LocalSearchEngine.CANCEL_CHECK_TARGET_MS / gapMs
                ).coerceIn(1L, LocalSearchEngine.CANCEL_CHECK_INTERVAL.toLong()).toInt()
            lastCheckMs = nowMs
        } else if ((cancelCountdown and (LocalSearchEngine.CANCEL_CLOCK_STRIDE - 1)) == 0) {
            // The window is tuned on the previous window's cost, so steps that turn expensive would grind out a
            // full window before the next poll; a clock glance every CANCEL_CLOCK_STRIDE steps forces it.
            if (sink.elapsedMs() - lastCheckMs >=
                LocalSearchEngine.CANCEL_CHECK_TARGET_MS * LocalSearchEngine.CANCEL_OVERRUN_FACTOR
            ) {
                cancelCountdown = 0
            }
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
                    cancelCountdown = 0
                    continue
                }
                if (repeated) continue
                if (params.nodeBudget?.allowance?.movesLeft() == 0L) continue
                val before = totalFlips
                val decided = decide(state, candidate, params.cancellation, sink.ls, startCompleter) { work ->
                    totalFlips += work
                    progress.charge(totalFlips)
                }
                if (decided is Completion.Witness) {
                    liveCompletion = decided
                    lastInitialCompletion = null
                }
                if (params.cancellation()) {
                    checkInitialCompletion = checkpoint != null && liveCompletion == null
                    cancelCountdown = 0
                    continue
                }
                lastInitialCompletion = candidate.takeUnless { decided is Completion.Witness }
                if (decided !is Completion.Witness) {
                    val work = totalFlips - before
                    nextMoveCompletion = totalFlips + minOf(work, Long.MAX_VALUE - totalFlips)
                }
                if (liveCompletion == null && totalFlips >= maxFlips) continue
            }
        }
        if (state.cost == 0L || liveCompletion != null) {
            // Each descent step is O(numVars); the once-per-CANCEL_CHECK_INTERVAL throttle above
            // is too coarse to keep the optimize phase deadline-responsive. One extra poll per
            // descent step is negligible against the step's own cost.
            while (params.cancellation()) {
                if (checkpoint != null) {
                    reportProgress()
                    yield(null)
                    continue
                }
                cancelled = true
                break
            }
            if (cancelled) break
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
                for (completed in weighted.prepareCost()) {
                    weighted.charge(completed)
                    while (checkpoint != null && (params.cancellation() || checkpoint.shouldPause(totalFlips))) {
                        reportProgress()
                        yield(null)
                    }
                    if (params.cancellation()) {
                        cancelled = true
                        break
                    }
                }
                if (cancelled) break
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
            val bestObj = bestScore.value
            val weightedExactImprovement = weighted != null && obj == bestObj && obj >= 9_007_199_254_740_992.0 &&
                bestWeightedCost?.let { weighted.exactCost() < it } == true
            val wideLinearImprovement = liveSnapshot != null && wideObjective && objective is LinearObjective &&
                currentBest != null && obj == bestObj && abs(obj) >= 9_007_199_254_740_992.0 &&
                currentBest.symbolicReals == null && currentBest.algebraicReals == null &&
                !hasSameCoordinates(liveSnapshot, currentBest) &&
                objective.evaluateExact(liveSnapshot) < objective.evaluateExact(currentBest)
            val mayImprove = when {
                startWitness != null -> scored?.isRefused() != true
                scored != null -> scored.mayImprove(obj)
                else -> obj < bestObj || weightedExactImprovement || wideLinearImprovement
            }
            if (mayImprove && state.intValuesInDomain()) {
                val decided = startWitness ?: decide(
                    state,
                    liveSnapshot ?: state.assignment.snapshot(),
                    params.cancellation,
                    sink.ls,
                    completer,
                ) { work -> totalFlips += work }
                if (decided !is Completion.Witness) {
                    if (checkpoint != null && decided is Completion.Undecided && params.cancellation()) {
                        reportProgress()
                        yield(null)
                        cancelCountdown = 0
                        continue
                    }
                    if (unboundedEmpty) break
                    val anchor = restartAnchor()
                    restartAndRepair(
                        state, anchor, params, checkpoint, ::reportProgress, freshRootLpSeed(anchor),
                    )
                    checkInitialCompletion = bestSample == null && completesStarts
                    restartCount++
                    flipsSinceRestart = 0
                    totalFlips++
                    continue
                }
                val solution = decided.sample
                val moved = completer != null && adoptReals(state, solution)
                val solved = if (scorer != null) scorer.incumbentScore(solution) ?: ObjectiveScore.NONE
                else ObjectiveScore.binary64(
                    if (completer != null || wideObjective) objective.evaluate(solution) else obj,
                )
                val previous = bestSample
                val improves = if (weightedExactImprovement) true else if ((completer != null || wideObjective) &&
                    objective is LinearObjective && previous != null &&
                    solution.symbolicReals == null && solution.algebraicReals == null &&
                    previous.symbolicReals == null && previous.algebraicReals == null
                ) objective.evaluateExact(solution) < objective.evaluateExact(previous) else solved < bestScore
                if (improves) {
                    completionMisses = 0
                    bestScore = solved
                    bestSample = solution
                    bestWeightedCost = weighted?.exactCost()
                    scored?.holdIncumbent(solution, solved, committed = true)
                    bestFoundAtMs = sink.elapsedMs()
                    params.onEvent?.invoke(SearchEvent.Incumbent(solved.value))
                    pooled.publish(solution, solved.value)
                    reportProgress()
                    yield(MinimizeResult.BestFound(solution, solved.value, TerminationReason.BudgetExhausted,
                        exactObjective = solved.exact))
                    if (unboundedEmpty) break
                    cancelCountdown = 0
                    continue
                }
                if (scored != null) {
                    // The walk stands on the completed point, which can score differently from the point graded.
                    obj = scored.currentScore()
                    scored.refuse(solution, obj)
                    if (moved) completionMisses++
                }
            }
            if (totalFlips >= maxFlips || unboundedEmpty) break
            val completionsSpent = completionMisses > feasibleResampleCap
            if (state.cost != 0L && !completionsSpent) continue
            when (feasibleMode) {
                // The objective is an appended `objective ≤ incumbent` factor; cost 0 means it holds, so tighten
                // the bound below this incumbent, reconcile only that factor and return to the feasibility fight.
                // Without a bound there is nothing to optimize, so restart.
                FeasibleDescent.RatchetAsConstraint -> {
                    if (ratchetBound != null) {
                        ratchetBound.tightenBelow(obj)
                        state.reevaluateFactor(problem.numFactors - 1)
                        totalFlips++
                        continue
                    }
                    restarts.onLocalOptimum(state, state.assignment.snapshot(), obj)
                    traceEnd(RepairEndpoint.FeasibleStall, state)
                    val anchor = restartAnchor()
                    restartAndRepair(
                        state, anchor, params, checkpoint, ::reportProgress, freshRootLpSeed(anchor),
                    )
                    checkInitialCompletion = bestSample == null && completesStarts
                    stallCount++
                    restartCount++
                    flipsSinceRestart = 0
                    totalFlips++
                    continue
                }

                // The strategy's own pickMove owns the feasible walk. Best-feasible is snapshotted above, so
                // wandering never loses the incumbent; a feasibility-breaking pick is reverted and retried, and
                // misses spend the resample allowance.
                FeasibleDescent.SelfOwned -> {
                    val m = if (completionsSpent) null else timing.inPhase("selection") {
                        feasibleStrategy.pickMove(state, params.cancellation)
                    }
                    totalFlips += state.proposalWork
                    state.proposalWork = 0L
                    if (m != null) {
                        feasibleMisses = 0
                        val costBefore = state.cost
                        val savedSnap = if (costBefore == 0L && m !is Move.BoolFlip) {
                            state.assignment.snapshot()
                        } else null
                        timing.inPhase("application") {
                            state.apply(m)
                            if (costBefore == 0L && state.cost != 0L) {
                                if (m is Move.BoolFlip) state.apply(m)
                                else revertMove(state, m, checkNotNull(savedSnap))
                            }
                        }
                        if (costBefore != 0L) roundFeedback?.record(costBefore, state.cost, totalFlips + 1)
                        flipsSinceRestart++
                        totalFlips++
                        continue
                    }
                    if (params.cancellation() || totalFlips >= maxFlips ||
                        params.nodeBudget?.allowance?.movesLeft() == 0L ||
                        checkpoint?.shouldPause(totalFlips) == true
                    ) {
                        cancelCountdown = 0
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
                    traceEnd(RepairEndpoint.PolicyLocalOptimum, state)
                    val anchor = restartAnchor()
                    restartAndRepair(
                        state, anchor, params, checkpoint, ::reportProgress, freshRootLpSeed(anchor),
                    )
                    checkInitialCompletion = bestSample == null && completesStarts
                    stallCount++
                    restartCount++
                    flipsSinceRestart = 0
                    totalFlips++
                    continue
                }
            }
        }
        if (restarts.shouldRestart(flipsSinceRestart)) {
            val anchor = restartAnchor()
            restartAndRepair(state, anchor, params, checkpoint, ::reportProgress, freshRootLpSeed(anchor))
            checkInitialCompletion = bestSample == null && completesStarts
            restartCount++
            flipsSinceRestart = 0
            totalFlips++
            roundFeedback?.endRound()
            continue
        }
        val costBefore = state.cost
        val move = timing.inPhase("selection") {
            if (unified) descentStrategy.pickMove(state, params.cancellation)
            else strategy.pickMove(state, params.cancellation)
        }
        if (move == null) {
            if (params.cancellation()) {
                cancelCountdown = 0
                continue
            }
            if (unboundedEmpty) break
            val anchor = restartAnchor()
            restartAndRepair(state, anchor, params, checkpoint, ::reportProgress, freshRootLpSeed(anchor))
            checkInitialCompletion = bestSample == null && completesStarts
            restartCount++
            flipsSinceRestart = 0
            totalFlips++
            roundFeedback?.endRound() // a restart ends the round; don't span it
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
        roundFeedback?.record(costBefore, state.cost, totalFlips)
    }
    reportProgress()
    traceEnd(RepairEndpoint.Censored, state)
    val reason = if (cancelled) TerminationReason.Cancelled else TerminationReason.BudgetExhausted
    sink.stop()
    sink.timedOut = reason == TerminationReason.BudgetExhausted
    sink.ls.recordWork(moves = totalFlips, restarts = restartCount, stalls = stallCount)
    progress.charge(totalFlips)
    // Feasible incumbent → violation 0 at its score; else carry the lowest residual cost reached.
    // Long.MAX_VALUE means we never improved on the initial assignment, so leave violation NaN.
    if (bestSample != null) {
        sink.ls.recordIncumbent(objective = bestScore.value, violation = 0.0, foundAtMs = bestFoundAtMs)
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
            MinimizeResult.BestFound(bestSample, bestScore.value, reason, sink.snapshot(),
                exactObjective = bestScore.exact)
        } else {
            MinimizeResult.Unknown(reason, sink.snapshot())
        },
    )
}

// BoolFlip self-inverts; IntSet recovers the old value from the baseline snapshot.
private fun revertMove(state: LocalSearchState, move: Move, baselineSnap: Sample) {
    when (move) {
        is Move.BoolFlip -> state.apply(move)

        is Move.IntSet -> {
            val old = baselineSnap.intValue(move.varId)
            if (old != state.assignment.intValue(move.varId)) state.apply(Move.IntSet(move.varId, old))
        }

        is Move.RealSet -> {
            val old = baselineSnap.approximateRealValue(move.varId)
            if (old.toRawBits() != state.assignment.realValue(move.varId).toRawBits()) {
                state.apply(Move.RealSet(move.varId, old))
            }
        }

        is Move.Compound -> {
            // Revert in reverse order so each part sees the post-apply state of the
            // ones after it (mirror of the forward `apply` order).
            for (part in move.parts.reversed()) revertMove(state, part, baselineSnap)
        }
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
