package com.eignex.klause.util

import kotlin.time.TimeSource

internal enum class PrimaryWorkerStage {
    OTHER, SOURCE_PREPARE, SOURCE_PRESOLVE, SOURCE_ROUTING, SOURCE_FACTOR_SELECTION, SOURCE_FACTOR_OWNERSHIP,
    SESSION_CONSTRUCTION, SESSION_INITIALIZE, SEARCH_COMPONENT_LAYOUT, EXACT_SOURCE_PREPARE, EXACT_SOURCE_ROW_FORM,
    THEORY_ASSERT, THEORY_PROPAGATE, THEORY_RETRACT, SOURCE_ASSERT, GUARD_PRODUCTION,
    SOURCE_POINT, SOURCE_POINT_ROW_SELECTION, SOURCE_POINT_ROW_CHECK, ACTIVE_POINT, POINT_HINTS,
    LP_QUERY, SOURCE_LP_LAYOUT, SOURCE_LP_INSTALL,
    LP_CERTIFY, LP_CERTIFY_BOUND_CONFLICT, LP_CERTIFY_MODEL, LP_CERTIFY_LADDER,
    LP_CERTIFY_RECONSTRUCTION, LP_CERTIFY_REFINEMENT, LP_CERTIFY_FARKAS, LP_FLOAT,
    LP_PREPARE, LP_PREPARE_ADOPTION, LP_PREPARE_BASIS, LP_PREPARE_COLUMNS, LP_PREPARE_COMPONENTS,
    LP_PREPARE_CONSTRUCTION, LP_PREPARE_PROJECTION, LP_PREPARE_RESERVATION, LP_PREPARE_ROW_VIEW, LP_PREPARE_SCALING,
    LP_ADOPT_PROJECTION, LP_ADOPT_SCALARS,
    LP_OPENING, LP_OPENING_RHS, LP_OPENING_TRIANGULAR, LP_DUAL_PHASE,
    LP_DUAL_CHECKPOINT, LP_DUAL_RHS, LP_DUAL_LEAVING, LP_DUAL_REDUCED_COSTS, LP_DUAL_ROW_PRODUCTS,
    LP_DUAL_ELIGIBILITY, LP_DUAL_ENTERING, LP_DUAL_CARRY_VALUES, LP_DUAL_UPDATE_WEIGHTS,
    LP_BASIS_FTRAN, LP_BASIS_BTRAN, LP_BASIS_UPDATE, LP_PRICING, LP_FEASIBILITY_REPAIR, LP_FEASIBILITY_SCAN, LP_OUTPUT,
    LP_REFACTOR_INITIAL, LP_REFACTOR_WARM_START, LP_REFACTOR_SINGULAR_RECOVERY, LP_REFACTOR_UPDATE_LIMIT,
    LP_REFACTOR_BACKEND_REQUESTED, LP_REFACTOR_RECONCILE_RECOVERY, LP_REFACTOR_NUMERICAL_RECOVERY, LP_REFACTOR_PRIMAL,
}

internal class PrimaryWorkerClock {
    private val origin = TimeSource.Monotonic.markNow()
    private val elapsed = LongArray(PrimaryWorkerStage.entries.size)
    private val calls = IntArray(PrimaryWorkerStage.entries.size)
    private val dual = LongArray(elapsed.size)
    private val certify = LongArray(elapsed.size)
    private var dualDepth = 0
    private var certifyDepth = 0
    private var dualAndCertify = 0L
    private var active = PrimaryWorkerStage.OTHER
    private var last = 0L

    private fun charge(): Long {
        val now = origin.elapsedNow().inWholeNanoseconds
        val duration = now - last
        elapsed[active.ordinal] += duration
        if (dualDepth != 0) dual[active.ordinal] += duration
        if (certifyDepth != 0) certify[active.ordinal] += duration
        if (dualDepth != 0 && certifyDepth != 0) dualAndCertify += duration
        last = now
        return now
    }

    fun enter(stage: PrimaryWorkerStage): PrimaryWorkerStage {
        charge()
        val parent = active
        active = stage
        calls[stage.ordinal]++
        if (stage == PrimaryWorkerStage.LP_DUAL_PHASE) dualDepth++
        if (stage == PrimaryWorkerStage.LP_CERTIFY_LADDER) certifyDepth++
        return parent
    }

    fun leave(parent: PrimaryWorkerStage) {
        charge()
        if (active == PrimaryWorkerStage.LP_DUAL_PHASE) dualDepth--
        if (active == PrimaryWorkerStage.LP_CERTIFY_LADDER) certifyDepth--
        active = parent
    }

    fun report(phase: String, slices: Int) {
        val total = charge()
        val buckets = PrimaryWorkerStage.entries.filter { elapsed[it.ordinal] > 0L || calls[it.ordinal] > 0 }
            .joinToString(",") { "${it.name}:${calls[it.ordinal]}:${elapsed[it.ordinal]}" }
        println("PRIMARY_WORKER_COST phase=$phase slice=$slices total=$total stages=$buckets")
        println("PRIMARY_LP_DETAIL phase=$phase slice=$slices dual=${breakdown(dual)} " +
            "certify=${breakdown(certify)} overlap=$dualAndCertify")
    }

    private fun breakdown(buckets: LongArray): String = PrimaryWorkerStage.entries
        .filter { buckets[it.ordinal] > 0L }
        .joinToString(",") { "${it.name}:${buckets[it.ordinal]}" }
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
