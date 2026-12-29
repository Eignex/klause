package com.eignex.klause.formats.flatzinc

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertFailsWith

@RunWith(Parameterized::class)
class FlatZincGlobalLimitsTest(private val source: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun sources(): List<Array<String>> = listOf(
            "constraint global_cardinality([1],[1],[4294967297]);",
            "constraint global_cardinality_low_up([1],[1],[4294967297],[4294967297]);",
            "constraint inverse_offsets([1],4294967297,[1],4294967297);",
        ).map { arrayOf(it) }
    }

    @Test
    fun `unsupported global constants should decline instead of wrapping`() {
        assertFailsWith<FlatZincParseException> { parseFlatZinc("$source solve satisfy;", exactFloats = true) }
    }
}
