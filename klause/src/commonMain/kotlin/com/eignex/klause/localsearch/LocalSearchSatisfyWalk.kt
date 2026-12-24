package com.eignex.klause.localsearch

import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStatsSink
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
                prepareSteps(state.assignment.copySteps(it, INITIAL_FACTOR_BATCH), params, checkpoint)
            }
        }
        // Bounded per yield, not per session: maxFlips elapsing without a fresh sample means the
        // search neighbourhood is effectively exhausted, so end the sequence.
        var flipsSinceYield = 0L
        var cancelCountdown = 0
        var lastCheckMs = 0L
        var moves = 0L
        var restartCount = 0L
        var stallCount = 0L
        var everFeasible = false
        val continuousStart = fixedDiscreteContinuous(state)
        var checkContinuousStart = continuousStart

        fun reportProgress() = progress.satisfaction(moves, restartCount, stallCount, bestCost, everFeasible)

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
                        LS_CANCEL_CHECK_INTERVAL.toLong() *
                            LS_CANCEL_CHECK_TARGET_MS / gapMs
                        ).coerceIn(1L, LS_CANCEL_CHECK_INTERVAL.toLong()).toInt()
                    lastCheckMs = nowMs
                } else if ((cancelCountdown and (LS_CANCEL_CLOCK_STRIDE - 1)) == 0 &&
                    sink != null &&
                    sink.elapsedMs() - lastCheckMs >=
                    LS_CANCEL_CHECK_TARGET_MS * LS_CANCEL_OVERRUN_FACTOR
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
                        sink?.ls?.recordWork(moves = moves, restarts = restartCount, stalls = stallCount)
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
                    if (checkpoint?.shouldPause(moves) == true) {
                        reportProgress()
                        yield(null)
                    }
                    continue
                }
                val move = timing.inPhase("selection") { strategy.pickMove(state, params.cancellation) }
                if (move == null) {
                    if (params.cancellation()) {
                        cancelCountdown = 0
                        continue
                    }
                    if (unboundedEmpty) break
                    if (strategy.escalateLocalMinimum(state)) {
                        stallCount++
                        moves++
                        flipsSinceRestart++
                        flipsSinceYield++
                        progress.charge(moves)
                        sink?.ls?.recordWork(moves = moves, restarts = restartCount, stalls = stallCount)
                        if (checkpoint?.shouldPause(moves) == true) {
                            reportProgress()
                            yield(null)
                        }
                        continue
                    }
                    countedRestart()
                    if (checkpoint?.shouldPause(moves) == true) {
                        reportProgress()
                        yield(null)
                    }
                    continue
                }
                applyMoveSteps(state, move, params, checkpoint, timing) {
                    progress.charge(moves)
                    progress.publishResidual()
                    sink?.ls?.recordWork(moves = moves, restarts = restartCount, stalls = stallCount)
                }
                moves++
                if (state.cost < bestCost) {
                    bestCost = state.cost
                    bestAnchor?.let { state.assignment.copyInto(it) }
                }
                flipsSinceRestart++
                flipsSinceYield++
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
