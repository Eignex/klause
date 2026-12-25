package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MODES
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.stats.SolveStats
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource
import kotlin.time.TimeSource

@RunWith(Parameterized::class)
class RunClockTest(private val extension: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun extensions(): List<String> = formatSources.keys.toList()
    }

    @Test
    fun `reading the source should count as parse time and what follows as solve time`() {
        val time = TestTimeSource()
        val context = RunContext(
            CliOptions(engine = "cp", parallel = 1, statistics = true), clock = RunClock(time),
        )
        val session = MODES.first { extension in it.extensions }.newSession()

        val reported = mutableListOf<RunTimes>()
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) {
                reported += times
            }
        }
        val solvable = withStdin(formatSources.getValue(extension), onRead = { time += 30.milliseconds }) {
            session.load("-", context)
        }
        time += 12.milliseconds
        SolveCore.solve(solvable, context, output)

        assertEquals(listOf(RunTimes(parseMs = 30L, totalMs = 42L)), reported)
    }
}

// A clock whose every reading asks [reading] for the time in milliseconds.
internal fun readingClock(reading: () -> Long): RunClock = RunClock(object : TimeSource.WithComparableMarks {
    override fun markNow(): ComparableTimeMark = ReadingMark(reading(), reading)
})

private class ReadingMark(private val at: Long, private val reading: () -> Long) : ComparableTimeMark {
    override fun elapsedNow(): Duration = (reading() - at).milliseconds
    override fun plus(duration: Duration): ComparableTimeMark =
        ReadingMark(at + duration.inWholeMilliseconds, reading)
    override fun minus(other: ComparableTimeMark): Duration = (at - (other as ReadingMark).at).milliseconds
    override fun equals(other: Any?): Boolean = other is ReadingMark && at == other.at
    override fun hashCode(): Int = at.hashCode()
}

// Reads the given milliseconds in order and then stays at the last.
internal fun scriptedClock(vararg readings: Long): RunClock {
    var next = 0
    return readingClock { readings[minOf(next++, readings.lastIndex)] }
}

// The times printed for each answer, in the order of the answers. No other test knows how they are printed.
internal fun printedTimes(text: String): List<RunTimes> {
    val printed = Regex("(solve|parse|total)Time[= ]([0-9.]+)").findAll(text)
        .map { it.groupValues[1] to (it.groupValues[2].toBigDecimal() * 1000.toBigDecimal()).toLong() }
    return printed.chunked(3) { it.toMap() }.map { ms ->
        val times = RunTimes(ms.getValue("parse"), ms.getValue("total"))
        assertEquals(times.solveMs, ms.getValue("solve"), "parse and solve should add up to the total")
        times
    }.toList()
}
