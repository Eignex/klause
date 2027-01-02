package com.eignex.klause.cli.stats

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.Cancellation
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// Times a run from the mark that its time limit counts from. A run that stops before its source is read spent all of
// its time parsing.
@InternalKlauseApi
class RunClock private constructor(private val started: ComparableTimeMark) {
    constructor(source: TimeSource.WithComparableMarks = TimeSource.Monotonic) : this(source.markNow())

    private var parseMs: Long? = null

    fun deadline(limitMs: Long): Cancellation = Cancellation.until(started + limitMs.milliseconds)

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
    fun next(times: RunTimes): RunClock = RunClock(started + times.totalMs.milliseconds)

    private fun elapsedMs(): Long = started.elapsedNow().inWholeMilliseconds
}

// Whole milliseconds, so that the printed parse and solve times add up to the printed total.
@InternalKlauseApi
data class RunTimes(val parseMs: Long, val totalMs: Long) {
    val solveMs: Long get() = totalMs - parseMs
}

@InternalKlauseApi
val TIME_STATS = setOf("solveTime", "parseTime", "totalTime")

@InternalKlauseApi
fun timeStatPairs(times: RunTimes): List<Pair<String, String>> =
    TIME_STATS.zip(listOf(times.solveMs, times.parseMs, times.totalMs)) { key, ms -> key to (ms / 1000.0).toString() }
