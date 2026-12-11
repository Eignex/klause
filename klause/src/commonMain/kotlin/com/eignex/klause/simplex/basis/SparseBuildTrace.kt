package com.eignex.klause.simplex.basis

import com.eignex.klause.util.monotonicNanos

internal enum class SparseBuildStage { SETUP, LOAD, ELIMINATE, EMIT }

internal class SparseBuildTrace(private val allocatedBytes: () -> Long) {
    private val nanos = LongArray(SparseBuildStage.entries.size)
    private val bytes = LongArray(nanos.size)
    private var lastBytes = allocatedBytes()
    private var lastTime = monotonicNanos()
    private var validBytes = lastBytes >= 0L

    fun mark(stage: SparseBuildStage) {
        val now = monotonicNanos()
        val allocated = allocatedBytes()
        if (allocated < lastBytes || allocated < 0L) validBytes = false
        nanos[stage.ordinal] += now - lastTime
        if (validBytes) bytes[stage.ordinal] += allocated - lastBytes
        lastTime = now
        lastBytes = allocated
    }

    fun report(
        dimension: Int, proposed: Boolean, limited: Boolean, result: String, work: LuBuildWork, order: SymbolicLu?,
    ) {
        val stages = SparseBuildStage.entries.joinToString(",") {
            "${it.name}:${nanos[it.ordinal]}:${bytes[it.ordinal]}"
        }
        println("SPARSE_BUILD n=$dimension proposed=$proposed limited=$limited result=$result input=${work.inputEntries} " +
            "pivots=${work.pivots} schur=${work.schurUpdates} factor=${work.factorEntries} " +
            "rowOrder=${order?.rowOrder?.contentHashCode()} columnOrder=${order?.columnOrder?.contentHashCode()} " +
            "validBytes=$validBytes stages=$stages")
    }
}
