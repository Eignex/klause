package com.eignex.klause.util

import kotlin.time.TimeSource

internal enum class PrimaryWorkerStage {
    OTHER, SOURCE_PREPARE, SOURCE_PRESOLVE, SOURCE_ROUTING, SOURCE_FACTOR_SELECTION, SOURCE_FACTOR_OWNERSHIP,
    SESSION_CONSTRUCTION, SESSION_INITIALIZE, SEARCH_COMPONENT_LAYOUT, EXACT_SOURCE_PREPARE, EXACT_SOURCE_ROW_FORM,
    THEORY_ASSERT, THEORY_PROPAGATE, THEORY_RETRACT, SOURCE_ASSERT, GUARD_PRODUCTION,
    SOURCE_POINT, SOURCE_POINT_ROW_SELECTION, SOURCE_POINT_ROW_CHECK, ACTIVE_POINT, POINT_HINTS,
    LP_QUERY, SOURCE_LP_LAYOUT, SOURCE_LP_INSTALL,
}

internal class PrimaryWorkerClock {
    private val origin = TimeSource.Monotonic.markNow()
    private val elapsed = LongArray(PrimaryWorkerStage.entries.size)
    private val calls = IntArray(PrimaryWorkerStage.entries.size)
    private var active = PrimaryWorkerStage.OTHER
    private var last = 0L

    private fun charge(): Long {
        val now = origin.elapsedNow().inWholeNanoseconds
        elapsed[active.ordinal] += now - last
        last = now
        return now
    }

    fun enter(stage: PrimaryWorkerStage): PrimaryWorkerStage {
        charge()
        val parent = active
        active = stage
        calls[stage.ordinal]++
        return parent
    }

    fun leave(parent: PrimaryWorkerStage) {
        charge()
        active = parent
    }

    fun report(phase: String, slices: Int) {
        val total = charge()
        val buckets = PrimaryWorkerStage.entries.filter { elapsed[it.ordinal] > 0L || calls[it.ordinal] > 0 }
            .joinToString(",") { "${it.name}:${calls[it.ordinal]}:${elapsed[it.ordinal]}" }
        println("PRIMARY_WORKER_COST phase=$phase slice=$slices total=$total stages=$buckets")
    }
}

internal expect var activePrimaryWorkerClock: PrimaryWorkerClock?

internal inline fun <T> observePrimaryWorkerCost(phase: String, slice: Int, block: () -> T): T {
    val enclosing = activePrimaryWorkerClock
    val clock = PrimaryWorkerClock()
    activePrimaryWorkerClock = clock
    try {
        return block()
    } finally {
        activePrimaryWorkerClock = enclosing
        clock.report(phase, slice)
    }
}

internal inline fun <T> measurePrimaryWorkerCost(stage: PrimaryWorkerStage, block: () -> T): T {
    val clock = activePrimaryWorkerClock ?: return block()
    val parent = clock.enter(stage)
    try {
        return block()
    } finally {
        clock.leave(parent)
    }
}
