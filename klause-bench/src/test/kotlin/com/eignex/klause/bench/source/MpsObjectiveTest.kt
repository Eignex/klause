package com.eignex.klause.bench.source

import com.eignex.klause.ir.ObjectiveSense
import com.github.luben.zstd.ZstdOutputStreamNoFinalizer
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.Arguments
import org.junit.jupiter.params.provider.MethodSource
import org.junit.jupiter.params.provider.ValueSource
import java.io.ByteArrayOutputStream
import java.nio.file.Path
import kotlin.test.assertEquals

class MpsObjectiveTest {
    companion object {
        @JvmStatic
        fun objectiveHeaders(): List<Arguments> = listOf(
            "OBJSENSE MAX", "OBJSENSE\n MAXIMIZE", "objsense max",
        ).map { directive ->
            Arguments.of(
                "$directive\n" + """
                    ROWS
                     N cost
                    COLUMNS
                     invalid columns
                """.trimIndent(),
                ObjectiveSense.MAXIMIZE,
            )
        } + listOf(
            Arguments.of("ROWS\n N cost", ObjectiveSense.MINIMIZE),
            Arguments.of("LAZYCONS\n N cost", ObjectiveSense.MINIMIZE),
            Arguments.of("ROWS\n N cost $ comment\n N ignored", ObjectiveSense.MINIMIZE),
            Arguments.of(
                """
                    * N comment
                    ROWS
                     L row
                    COLUMNS
                     x row 1
                """.trimIndent(),
                null,
            ),
            Arguments.of(
                """
                    ROWS
                     $ N comment
                     L row
                    ENDATA
                    ROWS
                     N ignored
                """.trimIndent(),
                null,
            ),
            Arguments.of(
                """
                    ROWS
                     L row
                    USERCUTS
                     N ignored
                """.trimIndent(),
                null,
            ),
        )

        @BeforeAll
        @JvmStatic
        fun initializeCodec() {
            ZstdOutputStreamNoFinalizer(ByteArrayOutputStream(), 1).use { it.write(ByteArray(0)) }
        }
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `objective metadata should support plain and compressed sources`(compressed: Boolean, @TempDir root: Path) {
        val source = root.resolve("source.mps").toFile().apply {
            writeText("NAME example\nOBJSENSE MAX\nROWS\n N cost\nENDATA\n")
        }
        val input = if (compressed) CorpusFiles.compress(source) else source

        assertEquals(ObjectiveSense.MAXIMIZE, MpsObjective.read(input))
    }

    @ParameterizedTest
    @MethodSource("objectiveHeaders")
    fun `objective sense should follow the header and objective row without parsing columns`(
        body: String,
        expected: ObjectiveSense?,
        @TempDir root: Path,
    ) {
        val source = root.resolve("source.mps").toFile().apply { writeText("NAME example\n$body\nENDATA\n") }

        assertEquals(expected, MpsObjective.read(source))
    }
}
