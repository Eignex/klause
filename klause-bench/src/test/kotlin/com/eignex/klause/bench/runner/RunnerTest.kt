package com.eignex.klause.bench.runner

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.ProblemKind
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import java.nio.file.Path
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class RunnerTest {
    @ParameterizedTest
    @ValueSource(strings = ["lp/semi-continuous.lp", "nl/simple.nl"])
    fun `LP and NL should take their kind from the catalog`(path: String) {
        val source = CorpusFetcher.workspaceRoot().resolve("klause-bench/smoke-corpus/$path")
        val format = if (path.endsWith(".lp")) Format.LP else Format.AMPL_NL
        val ref = ProblemRef(source.nameWithoutExtension, format, ProblemSource.Prepared(source),
            Category.OPTIMIZATION, Expected.Sat)

        assertTrue(ProblemKind.isCop(ref))
    }

    @ParameterizedTest
    @ValueSource(strings = ["MAX", "MIN"])
    fun `MPS direction should be readable without ingesting the model`(sense: String, @TempDir root: Path) {
        val source = root.resolve("source.mps").toFile().apply {
            writeText(
                """
                NAME example
                OBJSENSE $sense
                ROWS
                 N cost
                COLUMNS
                 invalid columns
                ENDATA
                """.trimIndent(),
            )
        }
        val ref = ProblemRef("linear", Format.MPS, ProblemSource.Prepared(source),
            Category.OPTIMIZATION, Expected.Unknown)

        val entry = ResolvedProblem(ref)

        assertTrue(entry.optimizes)
        assertEquals(sense == "MAX", entry.maximize)
        assertTrue(ProblemKind.isCop(ref))
    }

    @ParameterizedTest
    @ValueSource(strings = ["invalid source", "p wcnf 1 1 10\n10 1 0\n", "p wcnf 0 1 10\n7 0\n"])
    fun `weighted subprocess metadata should not parse the source`(text: String, @TempDir root: Path) {
        val source = root.resolve("source.wcnf").toFile().apply { writeText(text) }
        val ref = ProblemRef("weighted", Format.WCNF, ProblemSource.Prepared(source),
            Category.OPTIMIZATION, Expected.Unknown)

        val entry = ResolvedProblem(ref)

        assertTrue(entry.optimizes)
        assertFalse(entry.maximize)
    }
}
