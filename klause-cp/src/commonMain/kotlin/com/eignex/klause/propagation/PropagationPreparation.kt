package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession.Companion.prepareSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.awaitResult
import com.eignex.klause.util.work.paused
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.concurrent.Mutex

@InternalKlauseApi
class SharedPropagationIndexes(
    val problem: Problem,
    private val lock: Mutex,
) {
    private var building: Iterator<PropagationIndexes?>? = null
    private var completed: PropagationIndexes? = null

    @Suppress("TooGenericExceptionCaught") // A surviving worker must start a fresh iterator after any failure.
    internal fun advance(propagators: Array<Propagator>): PropagationIndexes? = lock.withLock {
        completed?.let { return@withLock it }
        val steps = building ?: PropagationIndexes.preparation(problem, propagators).iterator().also { building = it }
        val next = try {
            steps.next()
        } catch (cause: Throwable) {
            building = null
            throw cause
        }
        if (next != null) {
            completed = next
            building = null
        }
        next
    }

    fun release() = lock.withLock {
        building = null
        completed = null
    }
}

internal class MixedClausePreparation {
    var work = 0L
        private set

    fun visit(units: Long = 1L): Boolean {
        val batch = work / PROPAGATION_PREPARATION_BATCH_SIZE
        work += units
        return work / PROPAGATION_PREPARATION_BATCH_SIZE != batch
    }
}

internal class PropagationPreparation(
    problem: Problem,
    private val cancellation: ExecutionControl,
    propagationCancelFloor: Int,
    pbLearning: Boolean,
    cumulativeUnarySubsets: Boolean = false,
    costAware: Boolean = false,
    retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
    sharedIndexes: SharedPropagationIndexes? = null,
    allowMixedClauseWatches: Boolean = false,
    nativeWatchProjection: PropagationProblem? = null,
) {
    private val mixedClauses = if (allowMixedClauseWatches) MixedClausePreparation() else null
    private var state: PropagationState? = null
    internal var rootStarted = false
        private set
    private var result: PropagationSession? = null

    var isUnsat: Boolean = false
        private set

    val work: Long get() = state?.work ?: mixedClauses?.work ?: 0L
    val propagationNanos: Long get() = state?.propagationNanos ?: 0L
    fun learning(): Map<String, Long> = state?.factorQueue?.schedule?.snapshot() ?: emptyMap()
    fun preparationStatistics(): Map<String, Long> = state?.preparationStatistics() ?: emptyMap()

    private var steps: Iterator<PropagationSession?>? = iterator {
        val projections = PropagationProblem.preparation(
            problem, sharedIndexes = sharedIndexes, mixedClauses = mixedClauses,
        )
        val projected = paused(awaitResult(projections))
        val live = awaitResult(PropagationState.preparation(projected, pbLearning, mixedClauses, nativeWatchProjection))
        live.cancelFloor = propagationCancelFloor
        live.cumulativeUnarySubsets = cumulativeUnarySubsets
        if (costAware) live.factorQueue.schedule = PropagationSchedule()
        if (live.seeded) live.installRetainedRootClauses(retainedRootClauses)
        state = live
        yield(null)

        for (step in live.beginRootFixpoint()) yield(null)
        rootStarted = true
        yield(null)
        var conflict = settleFixpoint(live, cancellation)
        if (conflict == null && !live.runCancelled) {
            val installed = live.installBakedRootBools()
            if (installed < 0) conflict = live.conflictLevels ?: emptyIntArray()
            if (installed > 0) {
                val queue = if (live.nativeBaseClauses == null) live.beginSeedFixpoint(includeLearned = true) else null
                yield(null)
                if (queue != null) {
                    for (step in queue) yield(null)
                    yield(null)
                }
                conflict = settleFixpoint(live, cancellation)
            }
        }
        isUnsat = conflict != null
        yield(prepareSession(live, cancellation, conflict))
    }

    fun advance(): PropagationSession? {
        result?.let { return it }
        if (cancellation()) return null
        return checkNotNull(steps).next()?.also {
            result = it
            steps = null
        }
    }
}

internal suspend inline fun <T> SequenceScope<T?>.settleFixpoint(
    state: PropagationState,
    cancellation: ExecutionControl,
): IntArray? {
    while (true) {
        state.advanceRootFixpoint(cancellation)?.let { return it }
        if (!state.rootFixpointPending) return null
        yield(null)
    }
}

// A column of -1 entries, filled a batch per step.
internal suspend fun <T> SequenceScope<T?>.prepareAbsentColumn(size: Int): IntArray {
    val column = IntArray(size)
    yield(null)
    for (i in column.indices) {
        column[i] = -1
        if ((i + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
    }
    return column
}
