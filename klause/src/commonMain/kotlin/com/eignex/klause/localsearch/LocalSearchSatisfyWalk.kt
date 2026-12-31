package com.eignex.klause.localsearch

import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.pollStop
import com.eignex.util.numbers.saturatedAdd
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
        val progress = LocalSearchProgress(state, params, null, sink, checkpoint)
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
        val window = CancellationWindow(sink)
        var moves = 0L
        var restartCount = 0L
        var stallCount = 0L
        var everFeasible = false
        val continuousStart = fixedDiscreteContinuous(state)
        val singleFixedPoint = continuousStart && problem.factors.none { it.variables.reals.isNotEmpty() }
        var checkContinuousStart = continuousStart
        var refutationDelay = 0L
        var nextCompletionMove = 0L

        var partialWeights = false
        fun reportProgress() {
            progress.satisfaction(moves, restartCount, stallCount, bestCost, everFeasible)
            if (!partialWeights) warm?.captureFrom(state)
        }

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

        suspend fun SequenceScope<Sample?>.pause() {
            reportProgress()
            yield(null)
        }

        // The suspended walk owns the partial weights and the smoothing draw. Only a complete
        // pass may escape through the session, even when a one-shot search exits here.
        suspend fun SequenceScope<Sample?>.pauseWeights(): Boolean {
            partialWeights = true
            if (checkpoint == null) return false
            checkpoint.shouldPause(moves)
            do {
                pause()
            } while (params.cancellation())
            partialWeights = false
            return true
        }

        try {
            while (flipsSinceYield < maxFlips) {
                progress.observeResidual()
                if (params.nodeBudget?.allowance?.movesLeft() == 0L) return@sequence
                if (window.isDue()) {
                    while (params.cancellation()) {
                        if (checkpoint == null) return@sequence
                        pause()
                    }
                    if (params.nodeBudget?.allowance?.movesLeft() == 0L) return@sequence
                    window.open()
                }
                val continuousCandidate = if (checkContinuousStart) {
                    checkContinuousStart = false
                    state.completionCandidate()
                } else null
                if ((state.cost == 0L || continuousCandidate != null) && state.intValuesInDomain()) {
                    if (completion != null && continuousCandidate == null) state.refreshRealRows()
                    if (state.cost != 0L && continuousCandidate == null) continue
                    if (continuousCandidate == null && moves < nextCompletionMove) {
                        if (unboundedEmpty || singleFixedPoint) break
                        countedRestart(useAnchor = false)
                        if (checkpoint?.shouldPause(moves) == true) pause()
                        continue
                    }
                    val beforeMoves = moves
                    val decided = decide(
                        this@streamImpl,
                        state,
                        continuousCandidate ?: state.assignment.snapshot(),
                        params.cancellation,
                        sink?.ls,
                        checkpoint,
                        moves,
                        ::reportProgress,
                    ) { work ->
                        moves = saturatedAdd(moves, work)
                        flipsSinceYield = saturatedAdd(flipsSinceYield, work)
                    }
                    if (decided !is Completion.Witness) {
                        if (checkpoint != null && decided is Completion.Undecided && params.cancellation()) {
                            checkContinuousStart = continuousStart
                            checkpoint.shouldPause(moves)
                            pause()
                            continue
                        }
                        if (unboundedEmpty || singleFixedPoint) break
                        if (decided is Completion.Refuted) {
                            if (decided.factors.isEmpty()) {
                                val work = (moves - beforeMoves).coerceAtLeast(1L)
                                refutationDelay = if (refutationDelay == 0L) work
                                else maxOf(work, saturatedAdd(refutationDelay, refutationDelay))
                                nextCompletionMove = saturatedAdd(moves, refutationDelay)
                            } else {
                                refutationDelay = 0L
                                nextCompletionMove = 0L
                            }
                            if (bestCost == 0L) bestCost = Long.MAX_VALUE
                        }
                        if (state.cost == 0L) {
                            countedRestart(useAnchor = false)
                            if (checkpoint?.shouldPause(moves) == true) pause()
                            continue
                        }
                    } else {
                        refutationDelay = 0L
                        nextCompletionMove = 0L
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
                        warm?.captureFrom(state)
                        progress.charge(moves)
                        checkpoint?.shouldPause(moves)
                        yield(solution)
                        flipsSinceYield = 0
                        countedRestart(useAnchor = false)
                        bestCost = state.cost
                        bestAnchor?.let { state.assignment.copyInto(it) }
                        continue
                    }
                }
                if (restarts.shouldRestart(flipsSinceRestart)) {
                    countedRestart()
                    if (checkpoint?.shouldPause(moves) == true) pause()
                    continue
                }
                val move = timing.inPhase("selection") {
                    strategy.pickMove(state, params.cancellation) {
                        if (params.cancellation.pollStop(LOCAL_SEARCH_OPERATION_BATCH) && !pauseWeights()) {
                            return@sequence
                        }
                    }
                }
                if (move == null) {
                    if (params.cancellation()) {
                        window.expire()
                        continue
                    }
                    if (unboundedEmpty) break
                    val escalated = strategy.escalateLocalMinimum(state) {
                        if (params.cancellation.pollStop(LOCAL_SEARCH_OPERATION_BATCH) && !pauseWeights()) {
                            return@sequence
                        }
                    }
                    if (escalated) {
                        stallCount++
                        moves++
                        flipsSinceRestart++
                        flipsSinceYield++
                        progress.charge(moves)
                        sink?.ls?.recordWork(moves = moves, restarts = restartCount, stalls = stallCount)
                        if (checkpoint?.shouldPause(moves) == true) pause()
                        continue
                    }
                    countedRestart()
                    if (checkpoint?.shouldPause(moves) == true) pause()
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
                if (checkpoint?.shouldPause(moves) == true) pause()
            }
        } finally {
            // Sync learned weights back into warm state on natural exit or consumer cancel.
            // Abandoned sequences may not fire this; accepted loss.
            reportProgress()
        }
    }.withActiveLocalSearchTime(timing)
}
