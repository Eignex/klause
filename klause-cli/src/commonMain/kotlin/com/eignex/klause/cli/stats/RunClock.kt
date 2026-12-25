package com.eignex.klause.cli.stats

import com.eignex.klause.cli.nowMillis

// Times a run from the moment its time limit counts from. A run that stops before its source is read spent all of its
// time parsing.
internal class RunClock private constructor(private val now: () -> Long, val startedAtMs: Long) {
    constructor(now: () -> Long = ::nowMillis) : this(now, now())

    private var parseMs: Long? = null

    fun sourcePending() {
        parseMs = null
    }

    fun sourceRead() {
        parseMs = elapsedMs()
    }

    fun times(): RunTimes {
        val total = elapsedMs()
        return RunTimes(parseMs ?: total, total)
    }

    // The clock of what follows, from the very moment that [times] ended.
    fun next(times: RunTimes): RunClock = RunClock(now, startedAtMs + times.totalMs)

    private fun elapsedMs(): Long = now() - startedAtMs
}

// Whole milliseconds, so that the printed parse and solve times add up to the printed total.
internal data class RunTimes(val parseMs: Long, val totalMs: Long) {
    val solveMs: Long get() = totalMs - parseMs
}

internal val TIME_STATS = setOf("solveTime", "parseTime", "totalTime")

internal fun timeStatPairs(times: RunTimes): List<Pair<String, String>> =
    TIME_STATS.zip(listOf(times.solveMs, times.parseMs, times.totalMs)) { key, ms -> key to (ms / 1000.0).toString() }
