package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.klause.portfolio.sheepHeapCheckpoint
import com.eignex.klause.solver.builtInExecutionCapabilities
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.Mutex
import com.eignex.util.concurrent.guarded

internal const val PROPAGATION_PREPARATION_BATCH_SIZE: Int = 256

internal class SharedPropagationProjection private constructor(val problem: BakedProblem) {
    private val lock = Mutex()
    private var steps: Iterator<PropagationProblem?>? = null
    private var completed: PropagationProblem? = null

    fun advance(): PropagationProblem? = lock.guarded {
        completed ?: prepareBatch()
    }

    fun release() = lock.guarded {
        steps = null
        completed = null
    }

    @Suppress("TooGenericExceptionCaught") // A failed iterator cannot be resumed by another worker.
    private fun prepareBatch(): PropagationProblem? {
        val iterator = steps ?: PropagationProblem.preparation(problem).also { steps = it }
        return try {
            iterator.next()?.also {
                completed = it
                steps = null
            }
        } catch (failure: Throwable) {
            steps = null
            throw failure
        }
    }

    companion object {
        fun forBooleanOptimization(problem: BakedProblem): SharedPropagationProjection? {
            if (problem.numBoolVars == 0 || problem.numIntVars != 0 || problem.numRealVars != 0) return null
            if (problem.factorProjections?.nativePropagation == false) return null
            if (problem.factors.any { it.builtInExecutionCapabilities() == null }) return null
            return SharedPropagationProjection(problem)
        }
    }
}

internal class PropagationPreparation(
    problem: Problem,
    private val cancellation: ExecutionControl,
    private val propagationCancelFloor: Int,
    private val pbLearning: Boolean,
    private val cumulativeUnarySubsets: Boolean = false,
    private val attribution: Boolean = false,
    private val historicalTables: Boolean = false,
    private val costAware: Boolean = false,
    private val reasonPreflight: Boolean = false,
    private val retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
    sharedProjection: SharedPropagationProjection? = null,
) {
    private val shared = sharedProjection?.takeIf { it.problem === problem }
    private var projections = if (shared == null) PropagationProblem.preparation(problem) else null
    private var projection: PropagationProblem? = null
    private var state: PropagationState? = null
    private var states: Iterator<PropagationState?>? = null
    private var rootQueue: Iterator<Unit>? = null
    internal var rootStarted = false
        private set
    private var sessions: Iterator<PropagationSession?>? = null
    private var result: PropagationSession? = null

    var isUnsat: Boolean = false
        private set

    val work: Long get() = state?.work ?: 0L
    val propagationNanos: Long get() = state?.propagationNanos ?: 0L
    fun learning(): Map<String, Long> = (state?.factorAttribution?.snapshot() ?: emptyMap()) +
        (state?.propagationSchedule?.snapshot() ?: emptyMap())
    fun preparationStatistics(): Map<String, Long> = state?.preparationStatistics() ?: emptyMap()

    fun advance(): PropagationSession? {
        result?.let { return it }
        if (cancellation()) return null
        val projected = projection ?: run {
            projection = if (shared == null) checkNotNull(projections).next() else shared.advance()
            if (projection != null) {
                projections = null
                sheepHeapCheckpoint("cp-indexes-ready")
            }
            return null
        }
        val live = state ?: run {
            val builder = states ?: PropagationState.preparation(projected, pbLearning).also { states = it }
            state = builder.next()?.also {
                it.cancelFloor = propagationCancelFloor
                it.cumulativeUnarySubsets = cumulativeUnarySubsets
                if (attribution) it.factorAttribution = FactorAttribution()
                it.historicalTableReasons = historicalTables
                if (costAware) it.propagationSchedule = PropagationSchedule()
                it.reasonPreflight = reasonPreflight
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
        val builder = sessions ?: run {
            val conflict = live.advanceRootFixpoint(cancellation)
            if (conflict == null && live.rootFixpointPending) return null
            isUnsat = conflict != null
            PropagationSession.preparation(live, cancellation, conflict).also { sessions = it }
        }
        return builder.next()?.also {
            result = it
            sessions = null
        }
    }
}
