package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
data class LpNumericalDirectionalBounds(val down: Double?, val up: Double?)

@InternalKlauseApi
enum class LpProbeDirections { DOWN, UP, BOTH }

@InternalKlauseApi
enum class LpProbeDecline {
    CANCELLED,
    ALLOWANCE,
    OWNER,
    BUSY,
    STALE_POINT,
    NO_OPTIMUM,
    NO_POINT,
    SPLIT,
    CHILD,
    CERTIFICATE,
    GAIN,
    ZERO_LOGICAL_GAIN,
}

@InternalKlauseApi
data class LpProbeMetrics(val work: Long, val completed: Int = 0, val decline: LpProbeDecline? = null)

internal fun declinedProbe(reason: LpProbeDecline, observe: (LpProbeMetrics) -> Unit): Nothing? {
    observe(LpProbeMetrics(0L, decline = reason))
    return null
}

@InternalKlauseApi
interface LpDirectionalBoundSolver {
    fun numericalDirectionalBounds(
        point: LpModel, column: Int, split: Long, allowance: Long, minimumGain: Double?,
        token: ExecutionControl, directions: LpProbeDirections = LpProbeDirections.BOTH,
        retainDeductions: Boolean = true, observe: (LpProbeMetrics) -> Unit,
    ): LpNumericalDirectionalBounds?
}
