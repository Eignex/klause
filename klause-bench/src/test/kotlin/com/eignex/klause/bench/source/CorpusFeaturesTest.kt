package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.ExternalCollections
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.catalog.corpus
import com.eignex.klause.bench.lab.KlauseLabSuite
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CorpusFeaturesTest {
    @Test
    fun `committed feature table round trips and classifies compressed models`() {
        val workspace = Files.createTempDirectory("features-ws").toFile()
        val cache = Files.createTempDirectory("features-cache").toFile()
        try {
            val collection = cache.resolve("demo").apply { mkdirs() }
            collection.resolve("plain.mzn").writeText("var 1..4: x;\nconstraint x > 1;\nsolve satisfy;\n")
            val mps = collection.resolve("tiny.mps").apply {
                writeText("NAME t\nROWS\n N obj\nCOLUMNS\n    M 'MARKER' 'INTORG'\n    x obj 1\n    M 'MARKER' 'INTEND'\nENDATA\n")
            }
            CorpusFiles.compress(mps)
            collection.resolve("ignored.dzn").writeText("n = 4;\n")
            collection.resolve("ignored.cnf").writeText("p cnf 1 1\n1 0\n")

            val table = CommittedCorpusFeatures.fromCollection("demo", collection)
            CommittedCorpusFeatures.write(table, workspace)
            val loaded = assertNotNull(CommittedCorpusFeatures.load("demo", workspace))

            assertEquals(listOf("plain.mzn", "tiny.mps"), loaded.entries.map { it.path }.sorted())
            assertEquals(setOf("finite-cp"), loaded.entry("plain.mzn")?.themes)
            assertEquals("MIP", loaded.entry("tiny.mps")?.logic)
            assertEquals(setOf("mip"), loaded.entry("tiny.mps")?.themes)
        } finally {
            workspace.deleteRecursively()
            cache.deleteRecursively()
        }
    }

    @Test
    fun `declared features resolve deterministic indexed and vendored sources offline`() {
        val mps = ProblemRef(
            name = "fiber",
            format = Format.MPS,
            source = ProblemSource.External(ExternalCollections.miplib2003, "fiber.mps.zst"),
            category = Category.OPTIMIZATION,
            expected = Expected.Unknown,
        )
        val dimacs = ProblemRef(
            name = "ais8",
            format = Format.DIMACS,
            source = ProblemSource.External(ExternalCollections.satlibUf20, "uf20-01.cnf"),
            category = Category.SAT,
            expected = Expected.Sat,
        )
        val vendoredSmt = ProblemRef(
            name = "algebraic/cubic-positive",
            format = Format.SMTLIB,
            source = corpus("qfnra-v1/core/algebraic/cubic-positive.smt2"),
            category = Category.SAT,
            expected = Expected.Sat,
        )

        val mpsFeatures = KlauseLabSuite.declaredFeatures(mps, "miplib2003", emptyList())
        val dimacsFeatures = KlauseLabSuite.declaredFeatures(dimacs, "satlib-uf20-91", emptyList())
        val smtFeatures = KlauseLabSuite.declaredFeatures(
            vendoredSmt,
            "klause-bench/smoke-corpus/qfnra-v1/core/algebraic",
            emptyList(),
        )

        assertEquals("MIP", mpsFeatures["logic"])
        assertTrue("mip" in mpsFeatures["themes"].orEmpty().split(','))
        assertEquals("sat", dimacsFeatures["themes"])
        assertEquals("QF_NRA", smtFeatures["logic"])
        assertEquals("nonlinear-real", smtFeatures["themes"])
    }
}
