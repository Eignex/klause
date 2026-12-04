package com.eignex.klause.lp.engine

import com.eignex.klause.util.monotonicNanos

internal enum class LpStartupStage {
    PROJECTION, SCALING_RESERVATION, COMPONENTS, CONSTRUCTION, ADOPTION, BASIS,
    SCALING, CONDITIONING, SPARSE_COLUMNS, ROW_VIEW,
}

internal class LpOwnerStartupClock {
    private val started = monotonicNanos()
    private val elapsed = LongArray(LpStartupStage.entries.size)

    inline fun <T> measure(stage: LpStartupStage, block: () -> T): T {
        val start = monotonicNanos()
        try {
            return block()
        } finally {
            elapsed[stage.ordinal] += monotonicNanos() - start
        }
    }

    fun report(model: ExactLpModel, warm: Boolean, accepted: Boolean, meter: LpProjectionMeter, owner: RevisedSimplex?) {
        val total = monotonicNanos() - started
        val stages = LpStartupStage.entries.joinToString(" ") { stage ->
            val nanos = elapsed[stage.ordinal] + (owner?.startupClock?.elapsed?.get(stage.ordinal) ?: 0L)
            "${stage.name.lowercase()}=$nanos"
        }
        println(
            "LP_OWNER_START columns=${model.n} rows=${model.m} warm=$warm accepted=$accepted " +
                "scalingResult=${owner?.startupScalingResult ?: "none"} " +
                "matrixWork=${meter.matrixWork} vectorWork=${meter.vectorWork} allocation=${meter.allocation} " +
                "total=$total $stages",
        )
    }
}
