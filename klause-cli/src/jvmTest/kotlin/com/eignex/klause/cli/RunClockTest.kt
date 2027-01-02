package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.SolverModeSession
import com.eignex.klause.cli.mode.MODES
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.stats.SolveStats
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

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
        val session = MODES.first { extension in it.extensions }.newSession() as SolverModeSession

        val reported = mutableListOf<RunTimes>()
        val output = object : RecordingOutput() {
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
