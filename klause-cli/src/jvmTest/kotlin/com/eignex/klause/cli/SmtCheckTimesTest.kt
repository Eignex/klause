package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.util.Cancellation
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import java.util.concurrent.atomic.AtomicLong
import kotlin.test.Test
import kotlin.test.assertEquals

@RunWith(Parameterized::class)
class SmtCheckTimesTest(private val case: String) {
    companion object {
        private val scripts = mapOf(
            "core" to """
                (set-option :produce-unsat-cores true) (declare-const p Bool) (declare-const q Bool)
                (assert (! p :named a)) (assert (! (not p) :named b)) (assert (! q :named c))
                (check-sat) (get-unsat-core) (check-sat)
            """,
            "assumptions" to """
                (set-option :produce-unsat-assumptions true) (declare-const p Bool) (declare-const q Bool)
                (assert p) (check-sat-assuming (q (not p))) (get-unsat-assumptions) (check-sat)
            """,
            "recursive definition" to
                "(define-fun-rec f ((p Bool)) Bool (f p)) (assert (f true)) (check-sat) (check-sat)",
        )

        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun cases(): List<String> = scripts.keys.toList()
    }

    @Test
    fun `the totals of the checks should add up to the time of the last answer`() {
        val run = PolledRun(statistics = true)

        val times = printedTimes(run.output(scripts.getValue(case)))

        assertEquals(run.lastReading, times.filter { it.first == "totalTime" }.sumOf { it.second })
    }
}

// Runs a script on a clock that moves by a millisecond at each poll of the time limit.
internal class PolledRun(statistics: Boolean) {
    private val polls = AtomicLong()
    var lastReading = 0L
        private set
    private val context = RunContext(
        CliOptions(engine = "cp", parallel = 1, statistics = statistics),
        clock = RunClock { polls.get().also { lastReading = it } },
        deadline = Cancellation {
            polls.incrementAndGet()
            false
        },
    )

    fun output(script: String): String {
        val source = sourceFile(".smt2", script)
        return captureStdout { SmtLibMode.newSession().runCommands(source.absolutePath, context) }
    }
}
