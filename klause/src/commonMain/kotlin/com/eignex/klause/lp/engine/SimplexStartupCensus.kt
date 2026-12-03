package com.eignex.klause.lp.engine

import kotlin.time.TimeMark
import kotlin.time.TimeSource

internal enum class StartupPath { CONSTRUCTION, ADOPTION, BASIS_CREATION, PREPARED, COLD, RETAINED, IMPORT, RESTART }

internal enum class StartupStage {
    TOTAL,
    CONDITIONING,
    SCALING,
    CSC,
    COLUMN_VIEWS,
    ROW_VIEW,
    PROJECTION,
    SCALAR_REFRESH,
    ALLOWANCE,
    SEATING,
    FACTORIZATION,
    STATUS_REPAIR,
    OPENING_DUAL,
    FINITE_SIDES,
    BASIC_VALUES,
    DUAL_ENTRY,
}

internal class SimplexStartupCensus {
    private val stages = StartupStage.entries.size
    private val counts = IntArray(StartupPath.entries.size * stages)
    private val nanos = LongArray(counts.size)
    private var reported = false

    fun record(path: StartupPath, stage: StartupStage, elapsed: Long) {
        val index = path.ordinal * stages + stage.ordinal
        counts[index]++
        nanos[index] += elapsed
    }

    fun elapsed(path: StartupPath, stage: StartupStage, started: TimeMark) =
        record(path, stage, started.elapsedNow().inWholeNanoseconds)

    fun report(rows: Int, columns: Int, nonzeros: Int, scaled: Boolean, matrixReused: Boolean) {
        if (reported) return
        reported = true
        for (path in StartupPath.entries) {
            val first = path.ordinal * stages
            if (StartupStage.entries.none { counts[first + it.ordinal] > 0 }) continue
            println(buildString {
                append("; SIMPLEX_STARTUP path=$path rows=$rows columns=$columns nonzeros=$nonzeros")
                append(" scaled=$scaled matrixReused=$matrixReused")
                for (stage in StartupStage.entries) {
                    val index = first + stage.ordinal
                    if (counts[index] > 0) append(" ${stage.name}=${counts[index]}:${nanos[index]}")
                }
            })
        }
    }
}

internal inline fun <T> SimplexStartupCensus?.measureStartup(
    path: StartupPath,
    stage: StartupStage,
    block: () -> T,
): T {
    if (this == null) return block()
    val started = TimeSource.Monotonic.markNow()
    try {
        return block()
    } finally {
        elapsed(path, stage, started)
    }
}
