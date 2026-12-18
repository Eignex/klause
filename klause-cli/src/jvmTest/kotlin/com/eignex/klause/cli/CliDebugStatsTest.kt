package com.eignex.klause.cli

import com.eignex.klause.cli.command.parseSolveOptions
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.stats.CliDebugStats
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class CliDebugStatsTest {
    @Test
    fun `ordinary statistics should not initialize runtime instrumentation`() {
        val context = RunContext(
            options = CliOptions(statistics = true),
            debugEnabledByEnv = false,
            debugStatsFactory = { error("debug collector initialized") },
        )

        assertNull(context.debugStats)
    }

    @Test
    fun `debug flag should enable statistics and initialize the collector`() {
        val options = parseSolveOptions(arrayOf("--debug"))
        val collector = CliDebugStats { null }

        val context = RunContext(
            options = options,
            debugEnabledByEnv = false,
            debugStatsFactory = { collector },
        )

        assertTrue(context.statistics)
        assertSame(collector, context.debugStats)
    }

    @Test
    fun `environment debug setting should enable instrumentation without a flag`() {
        val collector = CliDebugStats { null }

        val context = RunContext(
            options = CliOptions(),
            debugEnabledByEnv = true,
            debugStatsFactory = { collector },
        )

        assertTrue(context.statistics)
        assertSame(collector, context.debugStats)
    }

    @Test
    fun `compilation statistics should separate startup from the measured invocation`() {
        var compilationMs = 24L
        val collector = CliDebugStats { compilationMs }
        compilationMs = 310L

        val pairs = collector.pairs().toMap()

        assertEquals("true", pairs["jvmCompilationSupported"])
        assertEquals("24", pairs["jvmCompilationStartupMs"])
        assertEquals("286", pairs["jvmCompilationMs"])
    }

    @Test
    fun `unsupported compilation monitoring should omit numeric counters`() {
        val collector = CliDebugStats { null }

        val pairs = collector.pairs().toMap()

        assertEquals("true", pairs["runtimeDebug"])
        assertEquals("false", pairs["jvmCompilationSupported"])
        assertFalse("jvmCompilationStartupMs" in pairs)
        assertFalse("jvmCompilationMs" in pairs)
    }
}
