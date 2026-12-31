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
            Arguments.of(
                """
                    /***
                    !Test
                    expected:
                    - !Result
                      status: SATISFIED
                    ***/
                    var 1..3: x;
                """.trimIndent(),
                Expected.Sat,
            ),
            Arguments.of(
                """
                    /***
                    expected:
                      status: UNSATISFIABLE
                    ***/
                """.trimIndent() + "\n",
                Expected.Unsat,
            ),
            Arguments.of(
                """
                    /***
                    status: OPTIMAL_SOLUTION
                    objective: 42
                    ***/
                """.trimIndent() + "\n",
                Expected.Opt(42),
            ),
            Arguments.of(
                """
                    /***
                    status: OPTIMAL_SOLUTION
                    ***/
                """.trimIndent() + "\n",
                Expected.Sat,
            ),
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
