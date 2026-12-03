package com.eignex.klause.util

import kotlin.time.TimeSource

internal enum class PrimaryWorkerStage(val floatingSolve: Boolean = false) {
    OTHER, SOURCE_PREPARE, SESSION_CONSTRUCTION, SESSION_INITIALIZE, SHARED_FIXPOINT, SHARED_RETRACTION,
    LEARNING, THEORY_ASSERT, THEORY_PROPAGATE, THEORY_RETRACT, SOURCE_ASSERT, GUARD_PRODUCTION,
    SOURCE_POINT, ACTIVE_POINT, POINT_HINTS, LP_QUERY, LP_PREPARE, LP_CERTIFY, LP_FLOAT(true),
    LP_FLOAT_PRICING(true), LP_FLOAT_FTRAN(true), LP_FLOAT_BTRAN(true), LP_FLOAT_UPDATE(true),
    LP_FLOAT_REFACTOR(true), LP_FLOAT_REPAIR(true), LP_FLOAT_FEASIBILITY_SCAN(true), LP_FLOAT_OUTPUT(true),
    LP_FLOAT_DUAL_LOOP(true), LP_FLOAT_RHS(true), LP_FLOAT_BASIS_ADAPTER(true), LP_FLOAT_DUAL_STEP(true),
    LP_FLOAT_DUAL_START(true), LP_FLOAT_DUAL_START_SCAN(true), LP_FLOAT_PRICING_PREPARE(true), LP_FLOAT_SEATS(true),
    LP_FLOAT_QUALITY_EMPTY(true), LP_FLOAT_QUALITY_FORWARD(true), LP_FLOAT_QUALITY_TRANSPOSE(true),
}

internal class PrimaryWorkerClock {
    private val origin = TimeSource.Monotonic.markNow()
    private val elapsed = LongArray(PrimaryWorkerStage.entries.size)
    private val calls = IntArray(PrimaryWorkerStage.entries.size)
    private var active = PrimaryWorkerStage.OTHER
    private var last = 0L
    val inFloatingSolve: Boolean get() = active.floatingSolve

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

internal inline fun <T> measureFloatingWorkerCost(stage: PrimaryWorkerStage, block: () -> T): T {
    val clock = activePrimaryWorkerClock ?: return block()
    if (!clock.inFloatingSolve) return block()
    val parent = clock.enter(stage)
    try {
        return block()
    } finally {
        clock.leave(parent)
    }
}
