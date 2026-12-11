package com.eignex.klause.util

import kotlin.time.TimeSource

internal enum class PrimaryWorkerStage {
    OTHER, SOURCE_ASSERT, SOURCE_INSTALL, SOURCE_SCOPE, SOURCE_BUILD, SOURCE_BATCH,
    TERM_PREPARE, DEFINITION_APPEND, BOUND_COMMIT, EXACT_TRAIL_BATCH, GUARD_PRODUCTION,
    LP_QUERY, LP_PREPARE, OWNER_ADOPT, OWNER_APPLY, OWNER_PROJECTION, OWNER_REFRESH, LP_REFACTOR,
    LP_FLOAT_SOLVE, LP_CERTIFY_BOUND_CONFLICT, LP_CERTIFY_MODEL, LP_CERTIFY,
    LP_PRICING, LP_DUAL_ROW, LP_DUAL_ENTERING, LP_DUAL_LEAVING, LP_DUAL_REFRESH,
    LP_DUAL_FEASIBILITY, LP_COLUMN_PRODUCTS, LP_RHS_SEATS, LP_BASIS_SOLVE_ADAPTER, LP_BASIS_FOLD,
    LP_BASIS_FTRAN, LP_BASIS_BTRAN, LP_BASIS_UPDATE, LP_FEASIBILITY_REPAIR, LP_FEASIBILITY_SCAN, LP_OUTPUT,
    UPDATE_VALIDATE, UPDATE_MAP, UPDATE_SCRATCH, UPDATE_SPIKE, UPDATE_ROWS, UPDATE_ELIMINATE,
    UPDATE_VERIFY, UPDATE_COLUMNS, UPDATE_ORDER_AND_TRANSFORM, UPDATE_PUBLISH,
}

internal class PrimaryWorkerClock {
    private val origin = TimeSource.Monotonic.markNow()
    private val elapsed = LongArray(PrimaryWorkerStage.entries.size)
    private val inclusive = LongArray(PrimaryWorkerStage.entries.size)
    private val calls = IntArray(PrimaryWorkerStage.entries.size)
    private var active = PrimaryWorkerStage.OTHER
    private val checkStartElapsed = LongArray(PrimaryWorkerStage.entries.size)
    private val checkStartCalls = IntArray(PrimaryWorkerStage.entries.size)
    private var checks = 0
    private val observations = ArrayList<CheckObservation>()
    private val queryStartElapsed = LongArray(PrimaryWorkerStage.entries.size)
    private val queryStartCalls = IntArray(PrimaryWorkerStage.entries.size)
    private val queries = ArrayList<QueryObservation>()
    private val updateStartElapsed = LongArray(PrimaryWorkerStage.entries.size)
    private val updates = ArrayList<UpdateObservation>()
    var transitionNanos = 0L
        private set

    private class CheckObservation(val index: Int, val depth: Int, val elapsed: LongArray, val calls: IntArray)

    private class QueryObservation(
        val check: Int, val claim: String, val verdict: String, val point: Boolean, val reused: Boolean,
        val pivots: Int, val work: Long, val elapsed: LongArray, val calls: IntArray,
    )

    private class UpdateObservation(
        val check: Int, val slot: Int, val entering: Int, val support: Int, val age: Int, val outcome: String,
        val columnProducts: Long, val rowProducts: Long, val copiedEntries: Long, val elapsed: LongArray,
    )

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

    fun beginCheck() {
        checks++
        charge()
        elapsed.copyInto(checkStartElapsed)
        calls.copyInto(checkStartCalls)
    }

    fun endCheck(depth: Int) {
        charge()
        if (interesting.any { calls[it.ordinal] != checkStartCalls[it.ordinal] }) {
            observations += CheckObservation(checks, depth,
                LongArray(elapsed.size) { elapsed[it] - checkStartElapsed[it] },
                IntArray(calls.size) { calls[it] - checkStartCalls[it] })
        }
    }

    fun beginQuery() {
        charge()
        elapsed.copyInto(queryStartElapsed)
        calls.copyInto(queryStartCalls)
    }

    fun endQuery(claim: String, verdict: String, point: Boolean, reused: Boolean, pivots: Int, work: Long) {
        charge()
        queries += QueryObservation(checks, claim, verdict, point, reused, pivots, work,
            LongArray(elapsed.size) { elapsed[it] - queryStartElapsed[it] },
            IntArray(calls.size) { calls[it] - queryStartCalls[it] })
    }

    fun beginBasisUpdate() {
        charge()
        elapsed.copyInto(updateStartElapsed)
    }

    fun endBasisUpdate(
        slot: Int, entering: Int, support: Int, age: Int, outcome: String,
        columnProducts: Long, rowProducts: Long, copiedEntries: Long,
    ) {
        charge()
        updates += UpdateObservation(checks, slot, entering, support, age, outcome,
            columnProducts, rowProducts, copiedEntries, LongArray(elapsed.size) { elapsed[it] - updateStartElapsed[it] })
    }

    private fun buckets(times: LongArray, visits: IntArray): String = PrimaryWorkerStage.entries
        .filter { times[it.ordinal] > 0L || visits[it.ordinal] > 0 }
        .joinToString(",") { "${it.name}:${visits[it.ordinal]}:${times[it.ordinal]}" }

    fun report(phase: String, slice: Int) {
        val total = charge()
        println("PRIMARY_WORKER_COST phase=$phase slice=$slice total=$total stages=${buckets(elapsed, calls)}")
        println("PRIMARY_WORKER_SCOPES phase=$phase slice=$slice scopes=${buckets(inclusive, calls)}")
        for (check in observations) {
            val costs = buckets(check.elapsed, check.calls)
            println("PRIMARY_WORKER_CHECK phase=$phase slice=$slice check=${check.index} depth=${check.depth} stages=$costs")
        }
        for ((index, query) in queries.withIndex()) {
            val costs = buckets(query.elapsed, query.calls)
            println("PRIMARY_WORKER_QUERY phase=$phase slice=$slice query=${index + 1} check=${query.check} " +
                "claim=${query.claim} verdict=${query.verdict} point=${query.point} reused=${query.reused} " +
                "pivots=${query.pivots} work=${query.work} stages=$costs")
        }
        for ((index, update) in updates.withIndex()) {
            val stages = PrimaryWorkerStage.entries.filter { update.elapsed[it.ordinal] > 0L }
                .joinToString(",") { "${it.name}:${update.elapsed[it.ordinal]}" }
            println("PRIMARY_WORKER_BASIS_UPDATE phase=$phase slice=$slice update=${index + 1} check=${update.check} " +
                "slot=${update.slot} entering=${update.entering} support=${update.support} age=${update.age} " +
                "outcome=${update.outcome} columnProducts=${update.columnProducts} rowProducts=${update.rowProducts} " +
                "copiedEntries=${update.copiedEntries} stages=$stages")
        }
    }

    private companion object {
        val interesting = listOf(PrimaryWorkerStage.SOURCE_ASSERT, PrimaryWorkerStage.LP_QUERY,
            PrimaryWorkerStage.OWNER_ADOPT, PrimaryWorkerStage.OWNER_APPLY)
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

internal inline fun <T> observePrimaryWorkerCheck(depth: Int, block: () -> T): T {
    val clock = activePrimaryWorkerClock ?: return block()
    clock.beginCheck()
    try {
        return block()
    } finally {
        clock.endCheck(depth)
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
