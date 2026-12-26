package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.ExternalCollections
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.catalog.corpus
import com.eignex.klause.bench.lab.CorpusFeaturesSuite
import com.eignex.klause.bench.lab.KlauseLabSuite
import com.eignex.klause.bench.metric.InstanceClassifier
import com.eignex.klause.bench.withSystemProperties
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchStatus
import org.junit.jupiter.api.io.TempDir
import java.io.File
import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CorpusFeaturesTest {
    @Test
    fun `committed feature table round trips and classifies compressed models`(
        @TempDir workspace: File,
        @TempDir cache: File,
    ) {
        val collection = cache.resolve("demo").apply { mkdirs() }
        collection.resolve("plain.mzn").writeText("var 1..4: x;\nconstraint x > 1;\nsolve satisfy;\n")
        val mps = collection.resolve("tiny.mps").apply {
            writeText(
                "NAME t\nROWS\n N obj\nCOLUMNS\n    M 'MARKER' 'INTORG'\n" +
                    "    x obj 1\n    M 'MARKER' 'INTEND'\nENDATA\n",
            )
        }
        CorpusFiles.compress(mps)
        collection.resolve("ignored.dzn").writeText("n = 4;\n")
        collection.resolve("ignored.cnf").writeText("p cnf 1 1\n1 0\n")

        val table = CommittedCorpusFeatures.fromCollection("demo", collection)
        CommittedCorpusFeatures.write(table, workspace)
        val loaded = assertNotNull(CommittedCorpusFeatures.load("demo", workspace))

        assertEquals(listOf("plain.mzn", "tiny.mps"), loaded.entries.map { it.path }.sorted())
        assertEquals(setOf("cp"), loaded.entry("plain.mzn")?.themes)
        assertEquals("MIP", loaded.entry("tiny.mps")?.logic)
        assertEquals(setOf("mp-mip"), loaded.entry("tiny.mps")?.themes)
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
        val xcsp = ProblemRef(
            name = "Coloring-csp-lei450-05b_c23",
            format = Format.XCSP3,
            source = ProblemSource.External(
                ExternalCollections.xcsp3Csp,
                "CSP22to25/Coloring-csp-lei450-05b_c23.xml.zst",
            ),
            category = Category.CSP,
            expected = Expected.Unknown,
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
        val xcspFeatures = KlauseLabSuite.declaredFeatures(xcsp, "xcsp3-csp-22to25", emptyList())
        val smtFeatures = KlauseLabSuite.declaredFeatures(
            vendoredSmt,
            "klause-bench/smoke-corpus/qfnra-v1/core/algebraic",
            emptyList(),
        )

        assertEquals("MIP", mpsFeatures["logic"])
        assertEquals("mp-mip", mpsFeatures["themes"])
        assertEquals("bool-sat", dimacsFeatures["themes"])
        assertEquals("cp", xcspFeatures["themes"])
        assertEquals("QF_NRA", smtFeatures["logic"])
        assertEquals("smt-nonlinear-real", smtFeatures["themes"])
    }

    @Test
    fun `every committed corpus feature table uses known themes without conflating numerical and exact arithmetic`() {
        val workspace = CorpusFetcher.workspaceRoot()
        val dir = workspace.resolve(CommittedCorpusFeatures.DIRECTORY)
        val files = dir.listFiles { f -> f.name.endsWith(".tsv.gz") }.orEmpty().sortedBy { it.name }
        val knownThemes = InstanceClassifier.THEMES.toSet()
        val exactSmtRealThemes = setOf("smt-linear-real", "smt-nonlinear-real")

        assertTrue(files.isNotEmpty())
        for (file in files) {
            val id = file.name.removeSuffix(".tsv.gz")
            val table = assertNotNull(CommittedCorpusFeatures.load(id, workspace), id)
            assertTrue(table.entries.isNotEmpty(), id)
            for (entry in table.entries) {
                assertTrue(entry.themes.isNotEmpty(), "empty themes in $id/${entry.path}")
                assertTrue(
                    entry.themes.all { it in knownThemes },
                    "unknown theme in $id/${entry.path}: ${entry.themes}",
                )
                assertTrue(
                    entry.themes.none { it in exactSmtRealThemes },
                    "numerical collection $id/${entry.path} carries exact SMT real theme: ${entry.themes}",
                )
            }
        }
    }

    // The feature table the bench adapter publishes for `paths` of a collection holding `sources`.
    private fun publishedFeatures(root: Path, sources: Map<String, String>, paths: String): CorpusFeatureTable {
        val workspace = root.resolve("ws").toFile().apply { mkdirs() }
        val corpusRoot = root.resolve("corpus").toFile()
        val out = Files.createDirectories(root.resolve("out"))
        val col = corpusRoot.resolve("demo")
        for ((path, source) in sources) col.resolve(path).apply { parentFile.mkdirs() }.writeText(source)
        CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources("demo", col), workspace)
        return withSystemProperties("klause.workspace.root" to workspace.path) {
            val cases = CorpusFeaturesSuite.plan(BenchRequest(mapOf("collection" to "demo", "paths" to paths)))
            val result = CorpusFeaturesSuite.run(
                cases.single(),
                BenchContext(out, worktree = workspace.toPath(), corpusDirectory = corpusRoot.toPath()),
            )
            assertEquals(BenchStatus.SUCCESS, result.status)
            assertEquals("demo.tsv.gz", result.artifacts.single().path)
            assertNotNull(CommittedCorpusFeatures.load("demo", out.toFile()))
        }
    }

    @Test
    fun `corpus features bench adapter plans from index and classifies staged inputs`(@TempDir root: Path) {
        val sources = mapOf(
            "a.xml" to "<instance><constraints><sum><list>x</list></sum></constraints></instance>\n",
            "b.xml" to "<instance><constraints><circuit>x</circuit></constraints></instance>\n",
        )

        val published = publishedFeatures(root, sources, "a.xml,b.xml")

        assertEquals("linear", published.entry("a.xml")?.structure)
        assertEquals(setOf("cp"), published.entry("a.xml")?.themes)
        assertEquals("global", published.entry("b.xml")?.structure)
        assertEquals(setOf("cp"), published.entry("b.xml")?.themes)
    }

    @Test
    fun `corpus features bench adapter stages sibling minizinc includes when filtering paths`(@TempDir root: Path) {
        val path = "2010/bacp/bacp-1.mzn"
        val sources = mapOf(
            "2010/bacp/curriculum.mzn.model" to "var int: total;\nconstraint all_different([total]);\n",
            path to """
                include "curriculum.mzn.model";
                constraint total >= 0;
            """.trimIndent(),
        )

        val published = publishedFeatures(root, sources, path)

        assertEquals(listOf(path), published.entries.map { it.path })
        assertEquals("global", published.entry(path)?.structure)
        assertEquals(setOf("cp"), published.entry(path)?.themes)
    }
}
