package com.eignex.klause.localsearch

import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.result.SolveStatsSink
import kotlin.random.Random

internal fun LocalSearchEngine.streamImpl(
    params: LocalSearchParams,
    effectiveAssumptions: Assumptions,
    warm: WarmState? = null,
    sink: SolveStatsSink? = null,
    checkpoint: LocalSearchCheckpoint? = null,
): Sequence<Sample?> {
    val timing = phaseTimer(params, sink)
    val seed = params.randomSeed ?: Random.Default.nextLong()
    val maxFlips = moveCap(params)
    return sequence {
        val state = newSatisfyState(params, effectiveAssumptions, warm, seed, checkpoint, timing)
        val progress = LocalSearchProgress(state, params, warm, sink, checkpoint)
        var flipsSinceRestart = 0
        var bestCost = state.cost
        val unboundedEmpty = problem.numBoolVars == 0 && problem.numIntVars == 0 && problem.numRealVars == 0 &&
            maxFlips == Long.MAX_VALUE
        // Only the final built-in random policies ignore anchors; custom policies retain their protocol.
        val bestAnchor = if (configuredRestart is FixedCadenceRestart || configuredRestart is LubyRestart) {
            null
        } else {
            preparedValue(
                Assignment.preparation(problem.numBoolVars, problem.numIntVars, problem.numRealVars),
                params, checkpoint,
            ).also {
                prepareSteps(state.assignment.copySteps(it, LocalSearchEngine.INITIAL_FACTOR_BATCH), params, checkpoint)
            }
        }
        // Bounded per yield, not per session: maxFlips elapsing without a fresh sample means the
        // search neighbourhood is effectively exhausted, so end the sequence.
        var flipsSinceYield = 0L
        var cancelCountdown = 0
        var lastCheckMs = 0L
        var moves = 0L
        var restartCount = 0L
        var everFeasible = false
        val continuousStart = fixedDiscreteContinuous(state)
        var checkContinuousStart = continuousStart
        // Use the unwrapped restart policy so an adaptive one is detected past a sweep wrapper.
        val roundFeedback = LocalSearchEngine.RoundFeedback.of(strategy, configuredRestart)

        fun reportProgress() = progress.satisfaction(moves, restartCount, bestCost, everFeasible)

        // A restart transition consumes one unit of the maxFlips/maxInstructions allowance, same as
        // an applied move (see `LocalSearchParams.maxInstructions`).
        fun countedRestart(useAnchor: Boolean = true) {
            val anchor = if (useAnchor) bestAnchor?.snapshot() else null
            timing.inPhase("seeding") { restarts.restart(state, bestSoFar = anchor) }
            moves++
            flipsSinceYield++
            restartCount++
            flipsSinceRestart = 0
            checkContinuousStart = continuousStart
        }

        try {
            while (flipsSinceYield < maxFlips) {
                progress.observeResidual()
                if (params.nodeBudget?.allowance?.movesLeft() == 0L) return@sequence
                if (cancelCountdown-- <= 0) {
                    while (params.cancellation()) {
                        if (checkpoint == null) return@sequence
                        reportProgress()
                        yield(null)
                    }
                    val nowMs = sink?.elapsedMs() ?: 0L
                    val gapMs = maxOf(nowMs - lastCheckMs, 1L)
                    cancelCountdown = (
                        LocalSearchEngine.CANCEL_CHECK_INTERVAL.toLong() *
                            LocalSearchEngine.CANCEL_CHECK_TARGET_MS / gapMs
                        ).coerceIn(1L, LocalSearchEngine.CANCEL_CHECK_INTERVAL.toLong()).toInt()
                    lastCheckMs = nowMs
                } else if ((cancelCountdown and (LocalSearchEngine.CANCEL_CLOCK_STRIDE - 1)) == 0 &&
                    sink != null &&
                    sink.elapsedMs() - lastCheckMs >=
                    LocalSearchEngine.CANCEL_CHECK_TARGET_MS * LocalSearchEngine.CANCEL_OVERRUN_FACTOR
                ) {
                    cancelCountdown = 0
                }
                val continuousCandidate = if (checkContinuousStart) {
                    checkContinuousStart = false
                    state.completionCandidate()
                } else null
                if ((state.cost == 0L || continuousCandidate != null) && state.intValuesInDomain()) {
                    if (completion != null && continuousCandidate == null) state.refreshRealRows()
                    if (state.cost != 0L && continuousCandidate == null) continue
                    val decided = decide(
                        state,
                        continuousCandidate ?: state.assignment.snapshot(),
                        params.cancellation,
                        sink?.ls,
                    ) { work ->
                        moves += work
                        flipsSinceYield += work
                    }
                    if (decided !is Completion.Witness) {
                        if (checkpoint != null && decided is Completion.Undecided && params.cancellation()) {
                            checkContinuousStart = continuousStart
                            checkpoint.shouldPause(moves)
                            reportProgress()
                            yield(null)
                            continue
                        }
                        if (unboundedEmpty) break
                        countedRestart()
                        if (checkpoint?.shouldPause(moves) == true) {
                            reportProgress()
                            yield(null)
                        }
                        continue
                    }
                    val solution = decided.sample
                    if (!everFeasible) {
                        everFeasible = true
                        progress.publishResidual()
                        // Record at first feasibility, not in `finally`: the `firstOrNull` consumer
                        // suspends this coroutine at the `yield` below and never resumes it, so
                        // `finally` would not fire on the success path.
                        sink?.ls?.recordWork(moves = moves, restarts = restartCount, stalls = 0L)
                        sink?.ls?.recordIncumbent(
                            objective = Double.NaN,
                            violation = 0.0,
                            foundAtMs = sink.elapsedMs(),
                        )
                    }
                    // Sync warm state on every yield so streaming consumers that never drain the
                    // sequence still see captured weights.
                    progress.captureWarm()
                    progress.charge(moves)
                    checkpoint?.shouldPause(moves)
                    yield(solution)
                    flipsSinceYield = 0
                    countedRestart(useAnchor = false)
                    bestCost = state.cost
                    bestAnchor?.let { state.assignment.copyInto(it) }
                    continue
                }
                if (restarts.shouldRestart(flipsSinceRestart)) {
                    countedRestart()
                    roundFeedback?.endRound()
                    if (checkpoint?.shouldPause(moves) == true) {
                        reportProgress()
                        yield(null)
                    }
                    continue
                }
                val costBefore = state.cost
                val move = timing.inPhase("selection") { strategy.pickMove(state, params.cancellation) }
                if (move == null) {
                    if (params.cancellation()) {
                        cancelCountdown = 0
                        continue
                    }
                    if (unboundedEmpty) break
                    countedRestart()
                    roundFeedback?.endRound()
                    if (checkpoint?.shouldPause(moves) == true) {
                        reportProgress()
                        yield(null)
                    }
                    continue
                }
                applyMoveSteps(state, move, params, checkpoint, timing) {
                    progress.charge(moves)
                    progress.publishResidual()
                    sink?.ls?.recordWork(moves = moves, restarts = restartCount, stalls = 0L)
                }
                moves++
                if (state.cost < bestCost) {
                    bestCost = state.cost
                    bestAnchor?.let { state.assignment.copyInto(it) }
                }
                flipsSinceRestart++
                flipsSinceYield++
                roundFeedback?.record(costBefore, state.cost, moves)
                if (checkpoint?.shouldPause(moves) == true) {
                    reportProgress()
                    yield(null)
                }
            }
        } finally {
            // Sync learned weights back into warm state on natural exit or consumer cancel.
            // Abandoned sequences may not fire this; accepted loss.
            reportProgress()
        }
    }.withActiveLocalSearchTime(timing)
}
