package com.eignex.klause.util

import kotlin.time.TimeSource

internal enum class PrimaryWorkerStage {
    OTHER, SOURCE_ASSERT, SOURCE_INSTALL, SOURCE_SCOPE, SOURCE_BUILD, SOURCE_BATCH,
    SOURCE_MODEL_BUILD, SOURCE_STATE_INIT, SOURCE_OWNER_CONSTRUCTION,
    TERM_PREPARE, DEFINITION_APPEND, BOUND_COMMIT, EXACT_TRAIL_BATCH, GUARD_PRODUCTION,
    LP_QUERY, LP_PREPARE, OWNER_ADOPT, OWNER_APPLY, OWNER_PROJECTION, OWNER_REFRESH, LP_REFACTOR,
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
    private val allocatedBytes = LongArray(PrimaryWorkerStage.entries.size)
    private val allocationSamples = IntArray(PrimaryWorkerStage.entries.size)
    var transitionNanos = 0L
        private set

    private class CheckObservation(val index: Int, val depth: Int, val elapsed: LongArray, val calls: IntArray)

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

    fun recordAllocation(stage: PrimaryWorkerStage, before: Long, after: Long) {
        if (before < 0L || after < before) return
        allocatedBytes[stage.ordinal] += after - before
        allocationSamples[stage.ordinal]++
    }

    private fun buckets(times: LongArray, visits: IntArray): String = PrimaryWorkerStage.entries
        .filter { times[it.ordinal] > 0L || visits[it.ordinal] > 0 }
        .joinToString(",") { "${it.name}:${visits[it.ordinal]}:${times[it.ordinal]}" }

    fun report(phase: String, slice: Int) {
        val total = charge()
        println("PRIMARY_WORKER_COST phase=$phase slice=$slice total=$total stages=${buckets(elapsed, calls)}")
        println("PRIMARY_WORKER_SCOPES phase=$phase slice=$slice scopes=${buckets(inclusive, calls)}")
        if (allocationSamples.any { it > 0 }) {
            println("PRIMARY_WORKER_ALLOCATION phase=$phase slice=$slice stages=${buckets(allocatedBytes, allocationSamples)}")
        }
        for (check in observations) {
            val costs = buckets(check.elapsed, check.calls)
            println("PRIMARY_WORKER_CHECK phase=$phase slice=$slice check=${check.index} depth=${check.depth} stages=$costs")
        }
    }

    private companion object {
        val interesting = listOf(PrimaryWorkerStage.SOURCE_ASSERT, PrimaryWorkerStage.LP_QUERY,
            PrimaryWorkerStage.OWNER_ADOPT, PrimaryWorkerStage.OWNER_APPLY)
    }
}

internal expect var activePrimaryWorkerClock: PrimaryWorkerClock?
internal expect fun primaryWorkerAllocationCounter(): (() -> Long)?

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

internal inline fun <T> measurePrimaryWorkerAllocation(stage: PrimaryWorkerStage, block: () -> T): T {
    val clock = activePrimaryWorkerClock ?: return block()
    val counter = primaryWorkerAllocationCounter()
    val before = counter?.invoke() ?: -1L
    try {
        return measurePrimaryWorkerCost(stage, block)
    } finally {
        if (counter != null) clock.recordAllocation(stage, before, counter())
    }
}
