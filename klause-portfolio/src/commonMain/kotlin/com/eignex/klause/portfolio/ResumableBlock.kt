package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.engine.ResumableHandle
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.runAll

// One independent block's paused search together with what owns its engine.
@InternalKlauseApi
class ResumableBlock<H : ResumableHandle>(
    val handle: H,
    val workerLabel: String,
    val completeSearchAdmitted: Boolean,
    private val closeOwner: () -> Unit = {},
    val boundsDecisionsDirectly: Boolean = false,
) : AutoCloseable {
    private var closed = false
    private var cachedStats: SolveStats? = null

    val stats: SolveStats get() = cachedStats ?: handle.stats

    override fun close() {
        if (closed) return
        closed = true
        runAll(
            handle::close,
            { cachedStats = handle.stats },
            closeOwner,
        )
    }
}
