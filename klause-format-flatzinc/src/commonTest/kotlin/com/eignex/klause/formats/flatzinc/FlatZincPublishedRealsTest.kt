package com.eignex.klause.formats.flatzinc

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals

class FlatZincPublishedRealsTest {
    @Test
    fun `valid decimal coordinates should need no adjustment allowance`() {
        val program = parseFlatZinc("var 0.0..2.0: x; solve satisfy;")

        val published = program.publishedReals(
            { error("no booleans") },
            { error("no integers") },
            { 1.0 },
            ExecutionControl { true },
        )

        assertContentEquals(doubleArrayOf(1.0), published)
    }
}
