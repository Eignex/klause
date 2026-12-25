package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MODES
import com.eignex.klause.cli.stats.RunClock
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals

@RunWith(Parameterized::class)
class RunClockTest(private val extension: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun extensions(): List<String> = formatSources.keys.toList()
    }

    @Test
    fun `every format should mark the end of its parse once and report three times that add up`() {
        // The start of the run, the mark at the end of the parse, and the statistics.
        val clock = scriptedClock(0L, 30L, 42L)
        val context = RunContext(CliOptions(engine = "cp", parallel = 1, statistics = true), clock = clock)
        val path = sourceFile(".$extension", formatSources.getValue(extension)).absolutePath
        val session = MODES.first { extension in it.extensions }.newSession()

        val text = captureStdout {
            if (!session.runCommands(path, context)) {
                SolveCore.solve(session.load(path, context), context, session.output(context))
            }
        }

        assertEquals(listOf("solveTime" to 12L, "parseTime" to 30L, "totalTime" to 42L), printedTimes(text))
    }
}

// Reads the given milliseconds in order and then stays at the last.
internal fun scriptedClock(vararg readings: Long): RunClock {
    var next = 0
    return RunClock { readings[minOf(next++, readings.lastIndex)] }
}

// The printed time statistics in milliseconds, in their printed order.
internal fun printedTimes(text: String): List<Pair<String, Long>> =
    Regex("(solveTime|parseTime|totalTime)[= ]([0-9.]+)").findAll(text)
        .map { it.groupValues[1] to (it.groupValues[2].toBigDecimal() * 1000.toBigDecimal()).toLong() }.toList()
