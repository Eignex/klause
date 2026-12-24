package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.concurrent.Mutex

internal class SharedPropagationIndexes(
    val problem: Problem,
    private val lock: Mutex,
) {
    private var building: Iterator<PropagationIndexes?>? = null
    private var completed: PropagationIndexes? = null

    @Suppress("TooGenericExceptionCaught") // A surviving worker must start a fresh iterator after any failure.
    fun advance(propagators: Array<Propagator>): PropagationIndexes? = lock.withLock {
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
    private val propagationCancelFloor: Int,
    private val pbLearning: Boolean,
    private val cumulativeUnarySubsets: Boolean = false,
    private val costAware: Boolean = false,
    private val retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
    sharedIndexes: SharedPropagationIndexes? = null,
    allowMixedClauseWatches: Boolean = false,
    private val nativeWatchProjection: PropagationProblem? = null,
) {
    private val mixedClauses = if (allowMixedClauseWatches) MixedClausePreparation() else null
    private val projections = PropagationProblem.preparation(
        problem, sharedIndexes = sharedIndexes, mixedClauses = mixedClauses,
    )
    private var projection: PropagationProblem? = null
    private var state: PropagationState? = null
    private var states: Iterator<PropagationState?>? = null
    private var rootQueue: Iterator<Unit>? = null
    internal var rootStarted = false
        private set
    private var bakedRootBoolsInstalled = false
    private var sessions: Iterator<PropagationSession?>? = null
    private var result: PropagationSession? = null

    var isUnsat: Boolean = false
        private set

    val work: Long get() = state?.work ?: mixedClauses?.work ?: 0L
    val propagationNanos: Long get() = state?.propagationNanos ?: 0L
    fun learning(): Map<String, Long> = state?.factorQueue?.schedule?.snapshot() ?: emptyMap()
    fun preparationStatistics(): Map<String, Long> = state?.preparationStatistics() ?: emptyMap()

    fun advance(): PropagationSession? {
        result?.let { return it }
        if (cancellation()) return null
        val projected = projection ?: run {
            projection = projections.next()
            return null
        }
        val live = state ?: run {
            val builder = states ?: PropagationState.preparation(
                projected, pbLearning, mixedClauses, nativeWatchProjection,
            ).also { states = it }
            state = builder.next()?.also {
                it.cancelFloor = propagationCancelFloor
                it.cumulativeUnarySubsets = cumulativeUnarySubsets
                if (costAware) it.factorQueue.schedule = PropagationSchedule()
                if (it.seeded) it.installRetainedRootClauses(retainedRootClauses)
                states = null
            }
            return null
        }
        if (!rootStarted) {
            val queue = rootQueue ?: live.beginRootFixpoint().also { rootQueue = it }
            if (queue.hasNext()) queue.next() else {
                rootStarted = true
                rootQueue = null
            }
            return null
        }
        rootQueue?.let { queue ->
            if (queue.hasNext()) queue.next() else rootQueue = null
            return null
        }
        val builder = sessions ?: run {
            var conflict = live.advanceRootFixpoint(cancellation)
            if (conflict == null && live.rootFixpointPending) return null
            if (conflict == null && !bakedRootBoolsInstalled) {
                bakedRootBoolsInstalled = true
                if (!live.runCancelled) {
                    val installed = live.installBakedRootBools()
                    if (installed < 0) {
                        conflict = live.conflictLevels ?: emptyIntArray()
                    } else if (installed > 0) {
                        if (live.nativeBaseClauses == null) {
                            rootQueue = live.beginSeedFixpoint(includeLearned = true)
                        }
                        return null
                    }
                }
            }
            isUnsat = conflict != null
            PropagationSession.preparation(live, cancellation, conflict).also { sessions = it }
        }
        return builder.next()?.also {
            result = it
            sessions = null
        }
    }
}

// Runs a nested preparation inside this one, pausing after each of its steps. Inline, so it adds no frame to resume.
internal suspend inline fun <T, R : Any> SequenceScope<T?>.prepared(steps: Sequence<R?>): R {
    var result: R? = null
    for (next in steps) {
        if (next != null) result = next
        yield(null)
    }
    return checkNotNull(result)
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
