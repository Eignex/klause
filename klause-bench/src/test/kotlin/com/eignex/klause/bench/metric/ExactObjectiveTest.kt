package com.eignex.klause.bench.metric

import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.ValueSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class ExactObjectiveTest {
    @ParameterizedTest
    @CsvSource("6/-9,-2/3", "1.25,5/4", "12e3,12000")
    fun `decimal and rational text normalize to an exact value`(text: String, expected: String) {
        assertEquals(expected, ExactObjective.parse(text).toString())
    }

    @ParameterizedTest
    @ValueSource(strings = ["NaN", "Infinity", "1/0", "1/2/3", "1//2", "1.0/2", ""])
    fun `malformed objectives have no exact value`(text: String) {
        assertNull(ExactObjective.parse(text))
    }

    @ParameterizedTest
    @CsvSource("-2.5,-2.5", "1e2,100.0", "+1/-4,-0.25")
    fun `finite objectives have a numeric approximation`(text: String, expected: Double) {
        assertEquals(expected, ExactObjective.parse(text)?.approximate())
    }

    @Test
    fun `large fractions are reduced before conversion to double`() {
        val huge = "1" + "0".repeat(400)

        assertEquals(1.0, ExactObjective.parse("$huge/$huge")?.approximate())
    }

    @Test
    fun `objectives outside the double range have no finite approximation`() {
        assertNull(ExactObjective.parse("1e999")!!.approximate())
    }
}
