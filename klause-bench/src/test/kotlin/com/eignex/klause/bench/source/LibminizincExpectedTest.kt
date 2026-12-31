package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Expected
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.Arguments
import org.junit.jupiter.params.provider.MethodSource
import java.io.File
import kotlin.test.assertEquals

class LibminizincExpectedTest {
    companion object {
        @JvmStatic
        fun directives(): List<Arguments> = listOf(
            Arguments.of("/***\n!Test\nexpected:\n- !Result\n  status: SATISFIED\n***/\nvar 1..3: x;", Expected.Sat),
            Arguments.of("/***\nexpected:\n  status: UNSATISFIABLE\n***/\n", Expected.Unsat),
            Arguments.of("/***\nstatus: OPTIMAL_SOLUTION\nobjective: 42\n***/\n", Expected.Opt(42)),
            Arguments.of("/***\nstatus: OPTIMAL_SOLUTION\n***/\n", Expected.Sat),
            Arguments.of("int: n = 8;\nvar 1..n: x;\nsolve satisfy;", Expected.Unknown),
        )
    }

    @ParameterizedTest
    @MethodSource("directives")
    fun `model directives should determine the expected result`(
        content: String,
        expected: Expected,
        @TempDir root: File,
    ) {
        val model = root.resolve("model.mzn").apply { writeText(content) }

        assertEquals(expected, LibminizincExpected.parse(model))
    }
}
