package com.eignex.klause.solver.pipeline

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.runAll

internal class ResumableBlockSearch(
    val handle: ResumableSearch,
    val workerLabel: String,
    val completeSearchAdmitted: Boolean,
    private val statsProvider: () -> SolveStats,
    private val nativeBoundProvider: () -> FiniteObjectiveBound?,
    private val closeOwner: () -> Unit,
    val boundsDecisionsDirectly: Boolean = false,
) : AutoCloseable {
    private var closed = false
    private var cachedStats: SolveStats? = null
    private var cachedNativeBound: FiniteObjectiveBound? = null

    val stats: SolveStats get() = cachedStats ?: statsProvider()
    val nativeObjectiveBound: FiniteObjectiveBound?
        get() = if (closed) cachedNativeBound else nativeBoundProvider()

    override fun close() {
        if (closed) return
        closed = true
        runAll(
            { cachedNativeBound = nativeBoundProvider() },
            handle::close,
            { cachedStats = statsProvider() },
            closeOwner,
        )
    }
}
