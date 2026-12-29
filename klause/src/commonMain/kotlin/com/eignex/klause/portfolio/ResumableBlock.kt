package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableHandle
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.runAll

// One independent block's paused search together with what owns its engine.
internal class ResumableBlock<H : ResumableHandle>(
    val handle: H,
    val workerLabel: String,
    val completeSearchAdmitted: Boolean,
    private val nativeBoundProvider: () -> FiniteObjectiveBound? = { null },
    private val closeOwner: () -> Unit = {},
    val boundsDecisionsDirectly: Boolean = false,
) : AutoCloseable {
    private var closed = false
    private var cachedStats: SolveStats? = null
    private var cachedNativeBound: FiniteObjectiveBound? = null

    val stats: SolveStats get() = cachedStats ?: handle.stats
    val nativeObjectiveBound: FiniteObjectiveBound?
        get() = if (closed) cachedNativeBound else nativeBoundProvider()

    override fun close() {
        if (closed) return
        closed = true
        runAll(
            { cachedNativeBound = nativeBoundProvider() },
            handle::close,
            { cachedStats = handle.stats },
            closeOwner,
        )
    }
}
