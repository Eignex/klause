package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.FetchMethod
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.source.CommittedCorpusIndexes
import com.eignex.klause.bench.withSystemProperties
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchRequest
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.NullSource
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IndexedPlanningMiniZincTest {
    @ParameterizedTest
    @ValueSource(strings = ["mzn-bench", "hakank", "libminizinc-tests"])
    fun `MiniZinc suites plan offline with declared include trees when declared trees are enabled`(suite: String) =
        withCache { cache ->
            withSystemProperties(
                "klause.bench.corpusCache" to cache.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to "true",
                "klause.bench.declaredTrees" to "true",
                "http.proxyHost" to "127.0.0.1",
                "http.proxyPort" to "1",
                "https.proxyHost" to "127.0.0.1",
                "https.proxyPort" to "1",
            ) {
                val cases = KlauseLabSuite.plan(
                    BenchRequest(parameters = mapOf("suite" to suite, "max" to "2", "input-only" to "true")),
                )

                assertEquals(2, cases.size)
                for (case in cases) {
                    assertEquals("MINIZINC", case.attributes["format"], case.id)
                    assertTrue(case.inputs.isNotEmpty(), case.id)
                    assertTrue(case.inputs.all { it.root == BenchInputRoot.CORPUS && it.sha256 != null }, case.id)
                    assertEquals(case.inputs.size, case.inputs.map { it.path }.distinct().size, case.id)
                    val includes = case.inputs.filter { it.role == "include" }
                    assertTrue(includes.isNotEmpty(), "missing include tree for ${case.id}")
                    for (tree in includes) {
                        val members = case.inputs
                            .filter { it !in includes && it.path.startsWith("${tree.path}/") }
                            .associate { it.path.removePrefix("${tree.path}/") to requireNotNull(it.sha256) }
                        assertEquals(LabInputs.treeSha256(members), tree.sha256, tree.path)
                    }
                    val model = case.inputs.single { it.role == "model" }
                    assertTrue(
                        includes.any { model.path.startsWith("${it.path}/") },
                        "model dir missing for ${case.id}",
                    )
                }
                assertFalse(File(cache, "mzn-challenge").exists())
                assertFalse(File(cache, "hakank").exists())
                assertFalse(File(cache, "libminizinc-tests").exists())
            }
        }

    @ParameterizedTest
    @NullSource
    @ValueSource(strings = ["false"])
    fun `MiniZinc indexed planning stays disabled without declared trees`(declaredTrees: String?) =
        withCache { cache ->
            val workspace = File(cache, "workspace")
            val tree = File(cache, "materialized/${collection.id}")
            File(tree, "demo/model.mzn").apply { parentFile.mkdirs() }.writeText("solve satisfy;\n")
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(collection.id, tree), workspace)
            val ref = ProblemRef(
                "demo/model",
                Format.MINIZINC,
                ProblemSource.External(collection, "demo/model.mzn"),
                Category.CSP,
                Expected.Unknown,
            )

            val result = withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to File(cache, "fresh").path,
                "klause.bench.declaredInputs" to "true",
                "klause.bench.declaredTrees" to declaredTrees,
            ) { LabInputs.indexed(ref, inputOnly = true) }

            assertEquals(null, result)
        }

    private class MiniZincFixture(private val cache: File) {
        val workspace = File(cache, "workspace")
        val runtime = File(workspace, "${LabInputs.RUNTIME}/bin/minizinc").apply {
            parentFile.mkdirs()
            writeText("#!/bin/sh\n")
            setExecutable(true)
        }
        private val mznCollection = ExternalCollection(
            "mzn-fixture",
            "unused",
            "test",
            "mzn indexed fixture",
            FetchMethod.GitClone(depth = 1),
            includeDirs = listOf("shared/lib"),
            includesWithinDeclaredDirs = true,
        )
        val materialized = File(cache, "materialized/${mznCollection.id}")
        val files = mapOf(
            "pkg/sub/model.mzn" to """
                include "helper.mzn";
                solve satisfy;
            """.trimIndent() + "\n",
            "pkg/sub/helper.mzn" to "int: k = 1;\n",
            "pkg/sub/data/i1.dzn" to "n = 1;\n",
            "pkg/sub-extra/other.mzn" to "int: j = 2;\n",
            "shared/lib/common.mzn" to "int: c = 3;\n",
        )

        init {
            for ((rel, text) in files) {
                File(materialized, rel).apply { parentFile.mkdirs() }.writeText(text)
            }
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(mznCollection.id, materialized), workspace)
        }

        private val ref = ProblemRef(
            "pkg/sub/i1",
            Format.MINIZINC,
            ProblemSource.External(mznCollection, "pkg/sub/model.mzn"),
            Category.OPTIMIZATION,
            Expected.Unknown,
            data = ProblemSource.External(mznCollection, "pkg/sub/data/i1.dzn"),
        )

        fun plan(): List<BenchInput> = withSystemProperties(
            "klause.workspace.root" to workspace.path,
            "klause.bench.corpusCache" to File(cache, "fresh").path,
            "klause.bench.declaredInputs" to "true",
            "klause.bench.declaredTrees" to "true",
        ) { assertNotNull(LabInputs.indexed(ref, inputOnly = false)) }
    }

    @Test
    fun `MiniZinc indexed planning declares model data sibling dependencies and compiler`() = withCache { cache ->
        val fixture = MiniZincFixture(cache)
        val files = fixture.files

        val inputs = fixture.plan()

        val modelTree = LabInputs.treeSha256(
            mapOf(
                "data/i1.dzn" to sha256(files.getValue("pkg/sub/data/i1.dzn")),
                "helper.mzn" to sha256(files.getValue("pkg/sub/helper.mzn")),
                "model.mzn" to sha256(files.getValue("pkg/sub/model.mzn")),
            ),
        )
        val libTree = LabInputs.treeSha256(mapOf("common.mzn" to sha256(files.getValue("shared/lib/common.mzn"))))
        assertEquals(
            listOf(
                BenchInput(
                    "mzn-fixture/pkg/sub/model.mzn",
                    BenchInputRoot.CORPUS,
                    "model",
                    sha256(files.getValue("pkg/sub/model.mzn")),
                ),
                BenchInput(
                    "mzn-fixture/pkg/sub/data/i1.dzn",
                    BenchInputRoot.CORPUS,
                    "data",
                    sha256(files.getValue("pkg/sub/data/i1.dzn")),
                ),
                BenchInput("mzn-fixture/pkg/sub", BenchInputRoot.CORPUS, "include", modelTree),
                BenchInput("mzn-fixture/shared/lib", BenchInputRoot.CORPUS, "include", libTree),
                BenchInput(
                    "mzn-fixture/pkg/sub/helper.mzn",
                    BenchInputRoot.CORPUS,
                    "dependency",
                    sha256(files.getValue("pkg/sub/helper.mzn")),
                ),
                BenchInput(
                    "mzn-fixture/shared/lib/common.mzn",
                    BenchInputRoot.CORPUS,
                    "dependency",
                    sha256(files.getValue("shared/lib/common.mzn")),
                ),
                BenchInput(LabInputs.RUNTIME, BenchInputRoot.SOURCE, "compiler"),
            ),
            inputs,
        )
    }

    @Test
    fun `MiniZinc declared include trees reject altered and additional files`() = withCache { cache ->
        val fixture = MiniZincFixture(cache)
        val inputs = fixture.plan()
        val context = BenchContext(
            cache.toPath(),
            worktree = fixture.workspace.toPath(),
            corpusDirectory = File(cache, "materialized").toPath(),
        )
        LabInputs.verify(BenchCase("fixture", inputs = inputs), context, cacheDirectory = null)
        assertTrue(fixture.runtime.isFile)
        val tampered = inputs.map {
            if (it.path == "mzn-fixture/pkg/sub") it.copy(sha256 = "0".repeat(64)) else it
        }
        assertFailsWith<IllegalArgumentException> {
            LabInputs.verify(
                BenchCase("tampered", inputs = tampered),
                context,
                cacheDirectory = null,
            )
        }
        File(fixture.materialized, "pkg/sub/globals.mzn").writeText("predicate extra();\n")
        assertFailsWith<IllegalArgumentException> {
            LabInputs.verify(
                BenchCase("extra-file", inputs = inputs),
                context,
                cacheDirectory = null,
            )
        }
    }

    @Test
    fun `MiniZinc indexed planning declines collections with unverified cross-directory includes`() =
        withCache { cache ->
            val workspace = File(cache, "workspace")
            val mznCollection = ExternalCollection(
                "mzn-cross-dir",
                "unused",
                "test",
                "mzn cross-dir fixture",
                FetchMethod.GitClone(depth = 1),
            )
            val materialized = File(cache, "materialized/${mznCollection.id}")
            File(materialized, "pkg/sub/model.mzn").apply { parentFile.mkdirs() }
                .writeText(
                    """
                        include "../shared/helper.mzn";
                        solve satisfy;
                    """.trimIndent() + "\n",
                )
            File(materialized, "pkg/shared/helper.mzn").apply { parentFile.mkdirs() }
                .writeText("int: h = 1;\n")
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(mznCollection.id, materialized), workspace)
            val ref = ProblemRef(
                "pkg/sub/model",
                Format.MINIZINC,
                ProblemSource.External(mznCollection, "pkg/sub/model.mzn"),
                Category.CSP,
                Expected.Unknown,
            )

            val result = withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to File(cache, "fresh").path,
                "klause.bench.declaredInputs" to "true",
                "klause.bench.declaredTrees" to "true",
            ) { LabInputs.indexed(ref, inputOnly = true) }

            assertEquals(null, result)
        }
}
