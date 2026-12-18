package com.eignex.klause.cli

import com.eignex.klause.cli.config.parseDurationMillis
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class DurationParserTest {
    @Test
    fun `bare integer parses as milliseconds`() {
        assertEquals(0L, parseDurationMillis("0", "-t"))
        assertEquals(5000L, parseDurationMillis("5000", "-t"))
    }

    @Test
    fun `single unit suffixes convert to milliseconds`() {
        assertEquals(250L, parseDurationMillis("250ms", "-t"))
        assertEquals(30_000L, parseDurationMillis("30s", "-t"))
        assertEquals(120_000L, parseDurationMillis("2m", "-t"))
        assertEquals(3_600_000L, parseDurationMillis("1h", "-t"))
        assertEquals(1500L, parseDurationMillis("1.5s", "-t"))
    }

    @Test
    fun `compound durations sum their components`() {
        assertEquals(90_000L, parseDurationMillis("1m30s", "-t"))
        assertEquals(3_720_500L, parseDurationMillis("1h2m500ms", "-t"))
    }

    @Test
    fun `invalid or negative durations throw a usage error naming the flag`() {
        for (raw in listOf("", "abc", "-5", "-5s", "10d", "1m2x", "99999999999999999999h")) {
            val error = assertFailsWith<CliUsageException>(raw) { parseDurationMillis(raw, "-t") }
            assertTrue("-t" in error.message.orEmpty(), "$raw: ${error.message}")
        }
    }
}
