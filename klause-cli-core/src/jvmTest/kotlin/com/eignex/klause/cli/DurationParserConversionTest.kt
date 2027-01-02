package com.eignex.klause.cli

import com.eignex.klause.cli.config.parseDurationMillis
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals

@RunWith(Parameterized::class)
class DurationParserConversionTest(
    private val text: String,
    private val expected: Long,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun cases(): List<Array<Any>> = listOf(
            arrayOf("0", 0L),
            arrayOf("5000", 5_000L),
            arrayOf("250ms", 250L),
            arrayOf("1.5s", 1_500L),
            arrayOf("1m30s", 90_000L),
            arrayOf("1h2m500ms", 3_720_500L),
        )
    }

    @Test
    fun `duration parsing should convert bare milliseconds and unit expressions to milliseconds`() {
        assertEquals(expected, parseDurationMillis(text, "-t"))
    }
}
