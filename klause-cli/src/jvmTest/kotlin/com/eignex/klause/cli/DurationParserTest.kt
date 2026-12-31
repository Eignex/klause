package com.eignex.klause.cli

import com.eignex.klause.cli.config.parseDurationMillis
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class DurationParserTest {
    @Test
    fun `invalid or negative durations throw a usage error naming the flag`() {
        for (raw in listOf("", "abc", "-5", "-5s", "10d", "1m2x", "99999999999999999999h")) {
            val error = assertFailsWith<CliUsageException>(raw) { parseDurationMillis(raw, "-t") }
            assertTrue("-t" in error.message.orEmpty(), "$raw: ${error.message}")
        }
    }
}
