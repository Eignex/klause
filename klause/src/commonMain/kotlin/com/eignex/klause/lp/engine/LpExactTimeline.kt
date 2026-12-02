package com.eignex.klause.lp.engine

internal interface LpExactTimelineSpan {
    fun finish()
}

internal expect fun beginLpExactTimeline(phase: String, rows: Int, columns: Int): LpExactTimelineSpan?

internal inline fun <T> withLpExactTimeline(phase: String, rows: Int, columns: Int, block: () -> T): T {
    val span = beginLpExactTimeline(phase, rows, columns)
    return try {
        block()
    } finally {
        span?.finish()
    }
}
