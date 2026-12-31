package com.eignex.klause.cli

import com.eignex.klause.cli.config.parseDurationMillis
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class DurationParserTest {
    @Test
    fun `duration parsing should convert bare milliseconds and unit expressions to milliseconds`() {
        val cases = listOf(
            "0" to 0L,
            "5000" to 5_000L,
            "250ms" to 250L,
            "1.5s" to 1_500L,
            "1m30s" to 90_000L,
            "1h2m500ms" to 3_720_500L,
        )
        for ((text, expected) in cases) {
            assertEquals(expected, parseDurationMillis(text, "-t"), text)
        }
    }

    @Test
    fun `invalid or negative durations throw a usage error naming the flag`() {
        for (raw in listOf("", "abc", "-5", "-5s", "10d", "1m2x", "99999999999999999999h")) {
            val error = assertFailsWith<CliUsageException>(raw) { parseDurationMillis(raw, "-t") }
            assertTrue("-t" in error.message.orEmpty(), "$raw: ${error.message}")
        }
    }
}
