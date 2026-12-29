package com.eignex.klause.cli.mode

import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.cli.stats.TIME_STATS
import com.eignex.klause.cli.stats.timeStatPairs
import com.eignex.klause.formats.smtlib.SmtCheckObserver
import com.eignex.klause.formats.smtlib.SmtSessionResult

// Times each check from the answer printed before it, so the totals add up to what the time limit counted up to the
// last answer. What runs between two checks, such as extracting a core, counts for the next one. A check may call the
// solver several times: its parse ends when the first call has read its source, and the rest is solving.
internal class SmtCheckTimes(private var clock: RunClock, private val comments: Boolean) : SmtCheckObserver {
    private var awaitingSource = false

    override fun started() {
        clock.sourcePending()
        awaitingSource = true
    }

    // A check that the incremental solver declines is read again from its source, which then ends the parse.
    fun lowered() {
        if (awaitingSource) clock.sourceRead()
    }

    fun solvedIncrementally() {
        awaitingSource = false
    }

    fun sourceRead() {
        if (awaitingSource) clock.sourceRead()
        awaitingSource = false
    }

    override fun answered(result: SmtSessionResult): SmtSessionResult {
        val times = clock.times()
        clock = clock.next(times)
        awaitingSource = false
        return result.withTimes(times)
    }

    // The times of a single solver call stand in the result until the whole check is over.
    private fun SmtSessionResult.withTimes(times: RunTimes): SmtSessionResult {
        val pairs = timeStatPairs(times)
        val timed = if (statistics.any { (key, _) -> key in TIME_STATS }) {
            statistics.map { stat -> pairs.firstOrNull { it.first == stat.first } ?: stat }
        } else {
            statistics + pairs
        }
        if (!comments) return copy(statistics = timed)
        val lines = pairs.associate { (key, value) -> key to "$key=$value" }
        val commented = if (observations.any { it.substringBefore('=') in TIME_STATS }) {
            observations.map { lines[it.substringBefore('=')] ?: it }
        } else {
            observations + lines.values
        }
        return copy(statistics = timed, observations = commented)
    }
}
