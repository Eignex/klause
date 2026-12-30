package com.eignex.klause.backtrack

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SlicePreparation
import com.eignex.klause.propagation.PropagationPreparation
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.RetainedBooleanClause
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.resources.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.lifetimeCancellation
import com.eignex.klause.util.withLifetime
import com.eignex.klause.util.workScheduled
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

internal class PreparingSatisfaction(
    private val solver: BacktrackSolver,
    private val params: BacktrackParams,
    private val coreProjection: ExecutionControl? = null,
    private val containingSlice: ExecutionControl = ExecutionControl.Never,
    retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
    private val onCompletedQuery: ((PropagationSession, Boolean) -> Unit)? = null,
    allowMixedClauseWatches: Boolean = false,
    nativeWatchProjection: PropagationProblem? = null,
) : ResumableSolve, SlicePreparation {
    override var slicePreparationOnly: Boolean = false
        private set
    private val lifetime = params.cancellation.lifetimeCancellation()
    private var token = params.cancellation
    private val propagationToken = cancelledWhen({ token.deadline() }, { token.workScheduled() }) { token() }
    private var preparation: PropagationPreparation? = params.propagationPreparation(
        solver.problem, propagationToken,
        retainedRootClauses = retainedRootClauses,
        allowMixedClauseWatches = allowMixedClauseWatches,
        nativeWatchProjection = nativeWatchProjection,
    )
    private var session: PropagationSession? = null
    private var seeding: Iterator<PropagationResult?>? = null
    private var seed: PropagationResult? = null
    private var query: ResumableSatisfaction? = null
    private var closed = false
    private var retainedStats = SolveStats.EMPTY
    private var retainedWork = 0L
    private val sink = SolveStatsSink(backend = "backtrack").also { it.start() }
    internal val propagationWork: Long get() = session?.work ?: preparation?.work ?: 0L

    init {
        sink.search.learning = {
            val live = session
            val preparing = preparation
            when {
                live != null -> live.learnedLifecycle() + live.preparationStatistics()
                preparing != null -> preparing.learning() + preparing.preparationStatistics()
                else -> emptyMap()
            }
        }
        sink.search.propagationWork = { propagationWork }
        sink.search.rootPropagationWork = { session?.rootWork ?: preparation?.work ?: 0L }
        sink.search.propagationNanos = { session?.propagationNanos ?: preparation?.propagationNanos ?: 0L }
    }

    override val initialWork: Long = 0L
    override val work: Long
        get() = if (closed) retainedWork else query?.work ?: propagationWork / PROPAGATION_WORK_PER_NODE
    override val stats: SolveStats get() = if (closed) retainedStats else query?.stats ?: sink.snapshot()
    override val isDone: Boolean get() = query?.isDone == true
    override val preparationPending: Boolean get() = query?.preparationPending ?: true

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
        slicePreparationOnly = false
        query?.let {
            token = lifetime or global
            return it.runSlice(global, sliceMillis, sliceNodes)
        }
        check(!closed) { "query is closed" }
        if (sliceNodes == 0L) {
            slicePreparationOnly = true
            return null
        }
        val deadline = if (sliceMillis ==
            Long.MAX_VALUE) null else TimeSource.Monotonic.markNow() + sliceMillis.milliseconds
        val start = work
        val deadlineStop = deadline?.let { ExecutionControl.until(it) } ?: ExecutionControl.Never
        token = lifetime or global or containingSlice or deadlineStop or ExecutionControl {
            sliceNodes >= 0L && work - start >= sliceNodes
        }
        while (!token()) {
            val live = session
            if (live == null) {
                session = checkNotNull(preparation).advance()
                continue
            }
            if (seed == null) {
                val builder = seeding ?: live.prepareSeed(params.assumptions).also { seeding = it }
                seed = builder.next()
                continue
            }
            val handle = ResumableSatisfaction(
                solver, params.copy(cancellation = propagationToken.withLifetime(lifetime)),
                ownsWorkDebt = false, coreProjection = coreProjection,
                preparedSession = live, preparedSeed = seed,
                containingSlice = containingSlice,
                onCompletedQuery = onCompletedQuery,
            )
            query = handle
            preparation = null
            seeding = null
            val remaining = if (sliceNodes < 0L) -1L else (sliceNodes - (work - start)).coerceAtLeast(0L)
            val millis = deadline?.let {
                (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds.coerceAtLeast(0L)
            } ?: Long.MAX_VALUE
            token = lifetime or global
            if (remaining == 0L || millis == 0L || token()) {
                slicePreparationOnly = true
                return null
            }
            return handle.runSlice(global, millis, remaining)
        }
        slicePreparationOnly = true
        return null
    }

    override fun close() {
        if (closed) return
        retainedWork = work
        retainedStats = stats
        closed = true
        try {
            query?.close()
        } finally {
            sink.stop()
            preparation = null
            session = null
            seeding = null
        }
    }
}
