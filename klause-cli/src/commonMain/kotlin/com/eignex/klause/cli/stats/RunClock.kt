package com.eignex.klause.cli.stats

import com.eignex.klause.cli.nowMillis

// Times a run from the moment its time limit counts from. A run that stops before its source is read spent all of its
// time parsing.
internal class RunClock(private val now: () -> Long = ::nowMillis) {
    val startedAtMs: Long = now()
    private var parseMs: Long? = null

    fun sourceRead() {
        parseMs = elapsedMs()
    }

    fun times(): RunTimes {
        val total = elapsedMs()
        return RunTimes(parseMs ?: total, total)
    }

    // The clock of a run that starts where this one is read.
    fun next(): RunClock = RunClock(now)

    private fun elapsedMs(): Long = now() - startedAtMs
}

// Whole milliseconds, so that the printed parse and solve times add up to the printed total.
internal data class RunTimes(val parseMs: Long, val totalMs: Long) {
    val solveMs: Long get() = totalMs - parseMs
}

internal val TIME_STATS = setOf("solveTime", "parseTime", "totalTime")

internal fun timeStatPairs(times: RunTimes): List<Pair<String, String>> =
    TIME_STATS.zip(listOf(times.solveMs, times.parseMs, times.totalMs)) { key, ms -> key to (ms / 1000.0).toString() }
