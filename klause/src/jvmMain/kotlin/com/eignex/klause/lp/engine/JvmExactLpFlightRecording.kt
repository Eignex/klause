package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.Frac128
import com.eignex.util.numbers.BigFraction
import java.lang.management.ManagementFactory
import jdk.jfr.Event
import jdk.jfr.Name
import jdk.jfr.StackTrace

@Name("eignex.ExactLpStage")
@StackTrace(false)
internal class ExactLpStageEvent : Event() {
    @JvmField var stage: String = ""
    @JvmField var depth: Int = 0
    @JvmField var detail: String = ""
    @JvmField var threadCpuNanos: Long = -1L
}

private val exactLpThreadTimes = ManagementFactory.getThreadMXBean()

@Name("eignex.ExactLpPointTransition")
@StackTrace(false)
internal class ExactLpPointTransitionEvent : Event() {
    @JvmField var depth: Int = 0
    @JvmField var previousDepth: Int = -1
    @JvmField var sameRows: Boolean = false
    @JvmField var structuralColumns: Int = 0
    @JvmField var logicalColumns: Int = 0
    @JvmField var changedStructural: Int = 0
    @JvmField var changedLogical: Int = 0
    @JvmField var checkedSides: Int = 0
    @JvmField var repeatedSides: Int = 0
    @JvmField var repeatedSeats: Int = 0
}

private class CheckedPointObservation(
    val depth: Int,
    val matrix: List<List<Pair<Int, BigFraction>>>,
    val rhs: List<BigFraction>,
    val bounds: List<ExactLpBounds>,
    val coordinates: List<Frac128>,
    val statuses: Array<VarStatus>?,
)

private val lastCheckedPoint = ThreadLocal<CheckedPointObservation>()

internal actual fun recordExactLpPointTransition(
    authority: ReconstructionAuthority,
    coordinates: List<Frac128>,
    statuses: Array<VarStatus>?,
) {
    if (authority.recordingDepth < 0) return
    val event = ExactLpPointTransitionEvent()
    if (!event.isEnabled) return
    val previous = lastCheckedPoint.get()
    event.depth = authority.recordingDepth
    event.previousDepth = previous?.depth ?: -1
    event.sameRows = previous != null && previous.matrix === authority.matrix && previous.rhs == authority.rhs
    event.structuralColumns = authority.n
    event.logicalColumns = authority.m
    for (column in coordinates.indices) {
        val bounds = authority.bounds[column]
        if (bounds.lower != null) event.checkedSides++
        if (bounds.upper != null) event.checkedSides++
        if (!event.sameRows) continue
        checkNotNull(previous)
        if (!coordinates[column].sameCoordinate(previous.coordinates[column])) {
            if (column < authority.n) event.changedStructural++ else event.changedLogical++
            continue
        }
        val priorBounds = previous.bounds[column]
        val lowerMatches = bounds.lower.sameEndpoint(priorBounds.lower)
        val upperMatches = bounds.upper.sameEndpoint(priorBounds.upper)
        if (bounds.lower != null && lowerMatches) event.repeatedSides++
        if (bounds.upper != null && upperMatches) event.repeatedSides++
        if (statuses != null && previous.statuses?.get(column) == statuses[column] &&
            statuses[column] != VarStatus.BASIC && lowerMatches && upperMatches
        ) {
            event.repeatedSeats++
        }
    }
    lastCheckedPoint.set(CheckedPointObservation(
        authority.recordingDepth, authority.matrix, authority.rhs, authority.bounds, coordinates, statuses?.copyOf(),
    ))
    event.commit()
}

private fun Frac128.sameCoordinate(other: Frac128): Boolean =
    nHi == other.nHi && nLo == other.nLo && dHi == other.dHi && dLo == other.dLo

private fun ExactLpSide?.sameEndpoint(other: ExactLpSide?): Boolean =
    this === other || (this != null && other != null && strict == other.strict && number.value == other.number.value)

internal actual fun beginExactLpStage(stage: String, depth: Int, detail: String): (() -> Unit)? {
    if (depth < 0) return null
    val event = ExactLpStageEvent()
    if (!event.isEnabled) return null
    event.stage = stage
    event.depth = depth
    event.detail = detail
    val threadId = Thread.currentThread().threadId()
    val cpuStart = exactLpThreadTimes.currentThreadCpuTime
    event.begin()
    return {
        event.end()
        if (cpuStart >= 0L && Thread.currentThread().threadId() == threadId) {
            val cpuEnd = exactLpThreadTimes.currentThreadCpuTime
            if (cpuEnd >= cpuStart) event.threadCpuNanos = cpuEnd - cpuStart
        }
        event.commit()
    }
}
