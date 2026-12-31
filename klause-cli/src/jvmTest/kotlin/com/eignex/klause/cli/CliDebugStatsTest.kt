package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import kotlin.test.Test
import kotlin.test.assertNull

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
}
