package com.eignex.klause.lp.engine

import com.eignex.klause.util.monotonicNanos

internal enum class PointActivityStage { ADMISSION, VECTOR, FIXED_INPUT, ACTIVITIES, BOUNDS, EXPORT, BASIS }

internal class PointActivityStageClock {
    private val started = monotonicNanos()
    private var stageStart = started
    private val nanos = LongArray(PointActivityStage.entries.size)
    var updates = 0

    fun begin() {
        stageStart = monotonicNanos()
    }

    fun finish(stage: PointActivityStage) {
        val now = monotonicNanos()
        nanos[stage.ordinal] += now - stageStart
        stageStart = now
    }

    fun report(work: Long, checks: Int, successes: Int, restarts: Int) {
        val total = monotonicNanos() - started
        val stages = PointActivityStage.entries.joinToString(" ") { "${it.name.lowercase()}=${nanos[it.ordinal]}" }
        println(
            "LP_ACTIVITY_STAGES work=$work checks=$checks successes=$successes restarts=$restarts " +
                "updates=$updates total=$total $stages",
        )
    }
}
