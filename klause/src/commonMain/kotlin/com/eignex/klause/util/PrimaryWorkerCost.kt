package com.eignex.klause.util

import kotlin.time.Clock
import kotlin.time.TimeSource

internal enum class PrimaryWorkerStage {
    OTHER, SOURCE_ASSERT, SOURCE_INSTALL, SOURCE_SCOPE, SOURCE_BUILD, SOURCE_BATCH,
    TERM_PREPARE, DEFINITION_APPEND, BOUND_COMMIT, EXACT_TRAIL_BATCH, GUARD_PRODUCTION,
    LP_QUERY, LP_PREPARE, OWNER_ADOPT, OWNER_APPLY, OWNER_PROJECTION, OWNER_REFRESH, LP_REFACTOR,
    LP_FLOAT_SOLVE, LP_CERTIFY_BOUND_CONFLICT, LP_CERTIFY_MODEL, LP_CERTIFY,
    LP_PRICING, LP_DUAL_ROW, LP_DUAL_ENTERING, LP_DUAL_LEAVING, LP_DUAL_REFRESH,
    LP_DUAL_FEASIBILITY, LP_COLUMN_PRODUCTS, LP_RHS_SEATS, LP_BASIS_SOLVE_ADAPTER, LP_BASIS_FOLD,
    LP_BASIS_FTRAN, LP_BASIS_BTRAN, LP_BASIS_UPDATE, LP_FEASIBILITY_REPAIR, LP_FEASIBILITY_SCAN, LP_OUTPUT,
}

internal class PrimaryWorkerClock {
    private val origin = TimeSource.Monotonic.markNow()
    private val epochNanos = Clock.System.now().let {
        it.epochSeconds * 1_000_000_000L + it.nanosecondsOfSecond - origin.elapsedNow().inWholeNanoseconds
    }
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
    private var queryStarted = 0L
    var transitionNanos = 0L
        private set

    private class CheckObservation(val index: Int, val depth: Int, val elapsed: LongArray, val calls: IntArray)

    private class QueryObservation(
        val check: Int, val claim: String, val verdict: String, val point: Boolean, val reused: Boolean,
        val pivots: Int, val work: Long, val elapsed: LongArray, val calls: IntArray,
        val startNanos: Long, val endNanos: Long,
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
        queryStarted = charge()
        elapsed.copyInto(queryStartElapsed)
        calls.copyInto(queryStartCalls)
    }

    fun endQuery(claim: String, verdict: String, point: Boolean, reused: Boolean, pivots: Int, work: Long) {
        val ended = charge()
        queries += QueryObservation(checks, claim, verdict, point, reused, pivots, work,
            LongArray(elapsed.size) { elapsed[it] - queryStartElapsed[it] },
            IntArray(calls.size) { calls[it] - queryStartCalls[it] }, queryStarted, ended)
    }

    private fun buckets(times: LongArray, visits: IntArray): String = PrimaryWorkerStage.entries
        .filter { times[it.ordinal] > 0L || visits[it.ordinal] > 0 }
        .joinToString(",") { "${it.name}:${visits[it.ordinal]}:${times[it.ordinal]}" }

    fun report(phase: String, slice: Int) {
        val total = charge()
        println("PRIMARY_WORKER_TIMELINE phase=$phase slice=$slice epochNs=$epochNanos durationNs=$total")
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
            println("PRIMARY_WORKER_QUERY_TIMELINE phase=$phase slice=$slice query=${index + 1} check=${query.check} " +
                "startNs=${query.startNanos} endNs=${query.endNanos}")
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
