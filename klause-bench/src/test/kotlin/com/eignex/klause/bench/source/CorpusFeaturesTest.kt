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
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchStatus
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
        assertEquals("mip", mpsFeatures["themes"])
        assertEquals("sat", dimacsFeatures["themes"])
        assertEquals("finite-cp", xcspFeatures["themes"])
        assertEquals("QF_NRA", smtFeatures["logic"])
        assertEquals("nonlinear-real", smtFeatures["themes"])
    }

    @Test
    fun `every committed corpus feature table uses known themes without conflating numerical and exact arithmetic`() {
        val workspace = CorpusFetcher.workspaceRoot()
        val dir = workspace.resolve(CommittedCorpusFeatures.DIRECTORY)
        val files = dir.listFiles { f -> f.name.endsWith(".tsv.gz") }.orEmpty().sortedBy { it.name }
        val knownThemes = InstanceClassifier.THEMES.toSet()
        val exactSmtRealThemes = setOf("linear-real", "nonlinear-real")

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

    @Test
    fun `corpus features bench adapter plans from index and classifies staged inputs`() {
        val root = Files.createTempDirectory("corpus-features-adapter")
        val workspace = root.resolve("ws").toFile().apply { mkdirs() }
        val corpusRoot = root.resolve("corpus").toFile().apply { mkdirs() }
        val out = root.resolve("out").apply { Files.createDirectories(this) }
        val savedWorkspace = System.getProperty("klause.workspace.root")
        try {
            val col = corpusRoot.resolve("demo").apply { mkdirs() }
            col.resolve("a.xml").writeText(
                "<instance><constraints><sum><list>x</list></sum></constraints></instance>\n",
            )
            col.resolve("b.xml").writeText(
                "<instance><constraints><circuit>x</circuit></constraints></instance>\n",
            )
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources("demo", col), workspace)
            System.setProperty("klause.workspace.root", workspace.path)

            val cases = CorpusFeaturesSuite.plan(BenchRequest(mapOf("collection" to "demo", "paths" to "a.xml,b.xml")))
            val result = CorpusFeaturesSuite.run(
                cases.single(),
                BenchContext(out, worktree = workspace.toPath(), corpusDirectory = corpusRoot.toPath()),
            )
            val loaded = assertNotNull(CommittedCorpusFeatures.load("demo", out.toFile()))

            assertEquals(BenchStatus.SUCCESS, result.status)
            assertEquals("demo.tsv.gz", result.artifacts.single().path)
            assertEquals(setOf("finite-cp"), loaded.entry("a.xml")?.themes)
            assertEquals(setOf("routing"), loaded.entry("b.xml")?.themes)
        } finally {
            if (savedWorkspace == null) System.clearProperty("klause.workspace.root")
            else System.setProperty("klause.workspace.root", savedWorkspace)
            root.toFile().deleteRecursively()
        }
    }

    @Test
    fun `corpus features bench adapter stages sibling minizinc includes when filtering paths`() {
        val root = Files.createTempDirectory("corpus-features-mzn")
        val workspace = root.resolve("ws").toFile().apply { mkdirs() }
        val corpusRoot = root.resolve("corpus").toFile().apply { mkdirs() }
        val out = root.resolve("out").apply { Files.createDirectories(this) }
        val savedWorkspace = System.getProperty("klause.workspace.root")
        try {
            val col = corpusRoot.resolve("demo").apply { mkdirs() }
            val dir = col.resolve("2010/bacp").apply { mkdirs() }
            dir.resolve("curriculum.mzn.model").writeText("var int: total;\nconstraint all_different([total]);\n")
            dir.resolve("bacp-1.mzn").writeText("include \"curriculum.mzn.model\";\nconstraint total >= 0;\n")
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources("demo", col), workspace)
            System.setProperty("klause.workspace.root", workspace.path)

            val cases = CorpusFeaturesSuite.plan(
                BenchRequest(mapOf("collection" to "demo", "paths" to "2010/bacp/bacp-1.mzn")),
            )
            val result = CorpusFeaturesSuite.run(
                cases.single(),
                BenchContext(out, worktree = workspace.toPath(), corpusDirectory = corpusRoot.toPath()),
            )
            val loaded = assertNotNull(CommittedCorpusFeatures.load("demo", out.toFile()))

            assertEquals(BenchStatus.SUCCESS, result.status)
            assertEquals(listOf("2010/bacp/bacp-1.mzn"), loaded.entries.map { it.path })
            assertEquals(setOf("globals", "open-int"), loaded.entry("2010/bacp/bacp-1.mzn")?.themes)
        } finally {
            if (savedWorkspace == null) System.clearProperty("klause.workspace.root")
            else System.setProperty("klause.workspace.root", savedWorkspace)
            root.toFile().deleteRecursively()
        }
    }
}
