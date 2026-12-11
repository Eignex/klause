package com.eignex.klause.util

import kotlin.time.TimeSource

internal enum class PrimaryWorkerStage {
    OTHER, SOURCE_PREPARE, SESSION_CONSTRUCTION, SESSION_INITIALIZE, SHARED_FIXPOINT, SHARED_RETRACTION,
    LEARNING, THEORY_ASSERT, THEORY_PROPAGATE, THEORY_RETRACT, SOURCE_ASSERT, GUARD_PRODUCTION,
    SOURCE_POINT, ACTIVE_POINT, POINT_HINTS, LP_QUERY, LP_PREPARE, LP_FLOAT, LP_CERTIFY,
    SOURCE_LP_LAYOUT, SOURCE_LP_INSTALL, LP_OPENING, LP_REFACTOR, LP_DUAL_PHASE,
    LP_BASIS_FTRAN, LP_BASIS_BTRAN, LP_BASIS_UPDATE, LP_PRICING, LP_FEASIBILITY_REPAIR,
    LP_FEASIBILITY_SCAN, LP_OUTPUT,
    LP_PREPARE_PROJECTION, LP_PREPARE_RESERVATION, LP_PREPARE_CONSTRUCTION, LP_PREPARE_COMPONENTS,
    LP_PREPARE_ADOPTION, LP_PREPARE_BASIS, LP_PREPARE_SCALING, LP_PREPARE_COLUMNS, LP_PREPARE_ROW_VIEW,
    LP_CERTIFY_BOUND_CONFLICT, LP_CERTIFY_MODEL, LP_RECONSTRUCT, LP_RECONSTRUCT_INPUT,
    LP_RECONSTRUCT_PRIMAL, LP_RECONSTRUCT_POINT,
    SEARCH_COMPONENT_LAYOUT, EXACT_SOURCE_PREPARE, EXACT_SOURCE_ROW_FORM, EXACT_COMPONENT_OPEN,
    SEARCH_SESSION_BUILD, SEARCH_HINT_SETUP, CLAUSE_INITIALIZE,
    LP_REFINE, LP_REFINE_AUTHORITY, LP_REFINE_AUXILIARY, LP_REFINE_MODEL, LP_REFINE_CHECK,
    LP_REFINE_BASIS, LP_REFINE_RESIDUAL, LP_REFINE_CORRECTION, LP_REFINE_NUMERICAL,
}

internal class PrimaryWorkerClock {
    private val origin = TimeSource.Monotonic.markNow()
    private val elapsed = LongArray(PrimaryWorkerStage.entries.size)
    private val inclusive = LongArray(PrimaryWorkerStage.entries.size)
    private val calls = IntArray(PrimaryWorkerStage.entries.size)
    private var active = PrimaryWorkerStage.OTHER
    var transitionNanos = 0L
        private set

    private fun charge(): Long {
        val now = origin.elapsedNow().inWholeNanoseconds
        elapsed[active.ordinal] += now - transitionNanos
        transitionNanos = now
        return now
    }

    fun enter(stage: PrimaryWorkerStage): PrimaryWorkerStage {
        charge()
        val parent = active
        active = stage
        calls[stage.ordinal]++
        return parent
    }

    fun leave(parent: PrimaryWorkerStage, started: Long) {
        inclusive[active.ordinal] += charge() - started
        active = parent
    }

    fun report(phase: String, slices: Int) {
        val total = charge()
        val buckets = PrimaryWorkerStage.entries.filter { elapsed[it.ordinal] > 0L || calls[it.ordinal] > 0 }
            .joinToString(",") { "${it.name}:${calls[it.ordinal]}:${elapsed[it.ordinal]}" }
        println("PRIMARY_WORKER_COST phase=$phase slice=$slices total=$total stages=$buckets")
        val scopes = PrimaryWorkerStage.entries.filter { calls[it.ordinal] > 0 }
            .joinToString(",") { "${it.name}:${calls[it.ordinal]}:${inclusive[it.ordinal]}" }
        println("PRIMARY_WORKER_SCOPES phase=$phase slice=$slices scopes=$scopes")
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
    val started = clock.transitionNanos
    try {
        return block()
    } finally {
        clock.leave(parent, started)
    }
}
