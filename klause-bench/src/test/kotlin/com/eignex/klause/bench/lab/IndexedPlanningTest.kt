package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.ArchiveSuite
import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.FetchMethod
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.source.CommittedCorpusIndexes
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.bench.source.CorpusIndex
import com.eignex.klause.bench.source.CorpusIndexes
import com.eignex.klause.bench.withSystemProperties
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchRequest
import com.github.luben.zstd.ZstdOutputStreamNoFinalizer
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.assertDoesNotThrow
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import java.io.ByteArrayOutputStream
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class IndexedPlanningTest {
    companion object {
        @BeforeAll
        @JvmStatic
        fun initializeCodec() {
            ZstdOutputStreamNoFinalizer(ByteArrayOutputStream(), 1).use { it.write(ByteArray(0)) }
        }
    }

    @ParameterizedTest
    @ValueSource(strings = ["model", "model:part"])
    fun `planning identifies decoded corpus bytes across zstd encodings`(name: String) =
        withCache { cache ->
            val workspace = File(cache, "workspace").apply { mkdir() }
            val suite = Catalog.dynamicSuites.first { it.id == "smtlib-qflra" }
            assertIs<ArchiveSuite>(suite)
            val relative = "${suite.layout.subDir}/fixture/$name.smt2"
            val packed = File(cache, "${suite.collection.id}/$relative.zst").apply { parentFile.mkdirs() }
            val request = BenchRequest(parameters = mapOf("suite" to suite.id, "name" to "fixture/$name"))
            val original = "(set-logic QF_LRA)\n(assert true)\n(check-sat)\n"
            val changed = original.replace("true", "false")
            withSystemProperties("klause.workspace.root" to workspace.path) {
                fun plan(text: String, checksum: Boolean): BenchInput {
                    ZstdOutputStreamNoFinalizer(packed.outputStream(), 1).setChecksum(checksum).use {
                        it.write(text.encodeToByteArray())
                    }
                    return withProperties(cache, declared = false) {
                        KlauseLabSuite.plan(request).single().inputs.single()
                    }
                }

                val first = plan(original, checksum = false)
                val firstEncoding = packed.readBytes().toList()
                val second = plan(original, checksum = true)
                assertNotEquals(firstEncoding, packed.readBytes().toList())
                val different = plan(changed, checksum = true)

                val digest = sha256(original)
                val expectedPath = if (':' !in name) "${suite.collection.id}/$relative" else
                    ".portable/$digest/input-model_part.smt2"
                assertEquals(BenchInput(expectedPath, BenchInputRoot.CORPUS, "model", digest), first)
                assertEquals(first, second)
                assertEquals(sha256(changed), different.sha256)
                val plain = File(cache, different.path)
                assertEquals(changed, plain.readText())
                assertEquals(changed, CorpusFiles.readText(File("${plain.path}.zst")))
            }
        }

    @Test
    fun `canonical committed inputs preserve identical declared and materialized plans`() = withCache { cache ->
        val materialized = File(cache, "materialized")
        val tree = File(materialized, collection.id)
        val plain = File(tree, "set/model.cnf")
        val packed = File("${plain.path}.zst").apply { parentFile.mkdirs() }
        ZstdOutputStreamNoFinalizer(packed.outputStream(), 1).use { it.write("original source".encodeToByteArray()) }
        File(materialized, ".index/${collection.id}.json").apply { parentFile.mkdirs() }.writeText(
            """{"collection":"${collection.id}","files":[
                {"path":"set/model.cnf.zst","sha256":"${"0".repeat(64)}","bytes":0}
            ]}""",
        )
        val workspace = File(cache, "workspace")
        CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(collection.id, tree), workspace)
        withSystemProperties("klause.workspace.root" to workspace.path) {
            val fresh = File(cache, "fresh")
            val declared = planned(fresh, declared = true)
            assertFalse(File(fresh, collection.id).exists())
            assertFalse(plain.exists())

            val actual = planned(materialized, declared = false)

            assertEquals(declared, actual)
            assertEquals("${collection.id}/set/model.cnf", actual.single().path)
            assertEquals("original source", plain.readText())
            assertTrue(packed.isFile)
            assertEquals(actual, planned(materialized, declared = false))
        }
    }

    @Test
    fun `canonical input materialization refuses changed original bytes`() = withCache { cache ->
        val materialized = File(cache, "materialized")
        val tree = File(materialized, collection.id)
        val plain = File(tree, "set/model.cnf").apply {
            parentFile.mkdirs()
            writeText("original source")
        }
        CorpusFiles.compress(plain)
        val workspace = File(cache, "workspace")
        CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(collection.id, tree), workspace)
        plain.writeText("modified source")
        CorpusFiles.compress(plain)
        withSystemProperties("klause.workspace.root" to workspace.path) {
            assertFailsWith<IllegalArgumentException> { planned(materialized, declared = false) }
        }
    }

    @Test
    fun `named archive selection preserves indexed provenance without fetching bytes`() = withCache { cache ->
        withSystemProperties("klause.workspace.root" to cache.path) {
            val suite = Catalog.dynamicSuites.first { it.id == "smtlib-qflra" }
            assertIs<ArchiveSuite>(suite)
            val materialized = File(cache, "materialized")
            val tree = File(materialized, suite.collection.id)
            for (path in listOf("a/one.smt2", "b/two.smt2.zst", "unrelated/other.smt2")) {
                File(tree, "${suite.layout.subDir}/$path").apply { parentFile.mkdirs() }.writeText("fixture")
            }
            val indexed = File(cache, "indexed")
            CorpusIndexes(indexed).save(CorpusIndex.of(suite.collection.id, tree))
            val names = listOf("b/two", "a/one", "missing/three")
            val expected = withProperties(materialized, declared = false) {
                Catalog.uncapped(suite.id).problems.associateBy { it.name }.let { all -> names.mapNotNull(all::get) }
            }
            val actual = withProperties(indexed, declared = true) { Catalog.named(suite.id, names) }
            assertEquals(expected, actual)
            assertFalse(
                File(indexed, suite.collection.id).exists(),
                "exact lookup must use the index without fetching corpus bytes",
            )
        }
    }

    @Test
    fun `declared input planning selects and hashes from the index without corpus bytes`() = withCache { cache ->
        val materialized = File(cache, "materialized").also { File(it, collection.id).let(::write) }
        val index = CorpusIndex.of(collection.id, File(materialized, collection.id))
        val indexed = File(cache, "indexed").also { CorpusIndexes(it).save(index) }

        val expected = planned(materialized, declared = false)
        val actual = planned(indexed, declared = true)

        assertEquals(expected, actual)
        assertEquals(
            listOf("one", "two", "three").map { name ->
                val path = files.keys.single { it.substringAfterLast('/').startsWith("$name.") }
                BenchInput("${collection.id}/$path", BenchInputRoot.CORPUS, "model", sha256(files.getValue(path)))
            },
            actual.sortedBy {
                listOf(
                    "one",
                    "two",
                    "three",
                ).indexOf(it.path.substringAfterLast('/').substringBefore('.'))
            },
        )
        assertFalse(File(indexed, collection.id).exists(), "planning must not materialize the collection")
        assertTrue(
            File(
                indexed,
                ".index",
            ).walkTopDown().filter { it.isFile }.all { it.extension == "json" || it.length() == 0L },
        )
    }

    @Test
    fun `mixed indexes use the plain hash without corpus bytes`() = withCache { cache ->
        val source = ProblemSource.External(collection, "model.cnf.zst")
        val ref = ProblemRef("model", Format.DIMACS, source, Category.SAT, Expected.Unknown)
        val plain = CorpusIndex.Entry("model.cnf", sha256("decoded"), 7)
        val packed = CorpusIndex.Entry("model.cnf.zst", sha256("packed"), 6)
        val expected = BenchInput("${collection.id}/${plain.path}", BenchInputRoot.CORPUS, "model", plain.sha256)
        CorpusIndexes(cache).save(CorpusIndex(collection.id, listOf(plain, packed)))

        val inputs = withProperties(cache, declared = true) { LabInputs.resolve(ref) }

        assertEquals(expected, inputs.single())
        assertFalse(File(cache, collection.id).exists())
    }

    @Test
    fun `nonportable committed corpus inputs plan offline identically to materialized staging`() = withCache { cache ->
        val materialized = File(cache, "materialized")
        val tree = File(materialized, collection.id)
        val samples = mapOf(
            "set/family-a/normalized-ppp:1,3-13,19.cnf" to "p cnf 1 1\n1 0\n",
            "set/dir:one/model.cnf" to "p cnf 1 1\n-1 0\n",
        )
        for ((rel, text) in samples) {
            val plain = File(tree, rel).apply {
                parentFile.mkdirs()
                writeText(text)
            }
            CorpusFiles.compress(plain)
        }
        val workspace = File(cache, "workspace")
        CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(collection.id, tree), workspace)
        withSystemProperties("klause.workspace.root" to workspace.path) {
            val fresh = File(cache, "fresh")
            val declared = planned(fresh, declared = true)
            assertFalse(File(fresh, collection.id).exists(), "nonportable indexed inputs must not fetch corpus bytes")

            val actual = planned(materialized, declared = false)

            assertEquals(declared, actual)
            assertTrue(declared.all { it.root == BenchInputRoot.CORPUS && ':' !in it.path })
            assertEquals(
                setOf(
                    ".portable/${sha256(samples.getValue("set/family-a/normalized-ppp:1,3-13,19.cnf"))}/" +
                        "input-normalized-ppp_1_3-13_19.cnf",
                    ".portable/${sha256(samples.getValue("set/dir:one/model.cnf"))}/input-model.cnf",
                ),
                declared.map { it.path }.toSet(),
            )
            for (input in actual) {
                assertTrue(File(materialized, input.path).isFile)
                assertTrue(File(materialized, "${input.path}.zst").isFile)
            }
        }
    }

    @Test
    fun `materialize inputs unpacks compressed corpus bytes even when declared inputs are enabled`() =
        withCache { cache ->
            val workspace = File(cache, "workspace")
            val tree = File(cache, collection.id)
            val modelText = """
                p cnf 1 1
                1 0
            """.trimIndent() + "\n"
            val plain = File(tree, "set/model.cnf").apply {
                parentFile.mkdirs()
                writeText(modelText)
            }
            CorpusFiles.compress(plain)
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(collection.id, tree), workspace)
            val ref = ProblemRef(
                "set/model",
                Format.DIMACS,
                ProblemSource.External(collection, "set/model.cnf"),
                Category.SAT,
                Expected.Unknown,
            )

            withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to cache.path,
                "klause.bench.declaredInputs" to "true",
                "klause.bench.materializeInputs" to "false",
            ) { LabInputs.resolve(ref, inputOnly = true) }
            assertFalse(plain.exists())

            val inputs = withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to cache.path,
                "klause.bench.declaredInputs" to "true",
                "klause.bench.materializeInputs" to "true",
            ) { LabInputs.resolve(ref, inputOnly = true) }

            assertTrue(plain.isFile)
            assertEquals(modelText, plain.readText())
            assertEquals(sha256(modelText), inputs.single().sha256)
        }

    @Test
    fun `materialize inputs file skips already stored cases and materializes only listed paths`() =
        withCache { cache ->
            val workspace = File(cache, "workspace")
            val tree = File(cache, collection.id)
            val storedText = """
                p cnf 1 1
                1 0
            """.trimIndent() + "\n"
            val missingText = """
                p cnf 1 1
                -1 0
            """.trimIndent() + "\n"
            val storedPlain = File(tree, "set/stored.cnf").apply {
                parentFile.mkdirs()
                writeText(storedText)
            }
            val missingPlain = File(tree, "set/missing.cnf").apply {
                parentFile.mkdirs()
                writeText(missingText)
            }
            CorpusFiles.compress(storedPlain)
            CorpusFiles.compress(missingPlain)
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(collection.id, tree), workspace)
            val missingList = File(cache, "missing.txt").apply {
                writeText("${collection.id}/set/missing.cnf\n")
            }
            val storedRef = ProblemRef(
                "set/stored",
                Format.DIMACS,
                ProblemSource.External(collection, "set/stored.cnf"),
                Category.SAT,
                Expected.Unknown,
            )
            val missingRef = ProblemRef(
                "set/missing",
                Format.DIMACS,
                ProblemSource.External(collection, "set/missing.cnf"),
                Category.SAT,
                Expected.Unknown,
            )

            val (storedInputs, missingInputs) = withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to cache.path,
                "klause.bench.materializeInputs" to "true",
                "klause.bench.materializeInputsFile" to missingList.path,
            ) {
                LabInputs.resolve(storedRef, inputOnly = true) to LabInputs.resolve(missingRef, inputOnly = true)
            }

            assertFalse(storedPlain.exists())
            assertEquals(sha256(storedText), storedInputs.single().sha256)
            assertTrue(missingPlain.isFile)
            assertEquals(missingText, missingPlain.readText())
            assertEquals(sha256(missingText), missingInputs.single().sha256)
        }

    @Test
    fun `materialize inputs refreshes a stale cached collection and preserves earlier staged inputs`() =
        withCache { cache ->
            val workspace = File(cache, "workspace")
            val upstream = File(cache, "upstream").apply { mkdirs() }
            File(upstream, "kept.txt").writeText("unchanged source\n")
            File(upstream, "bqp0.txt").writeText("fresh source\n")
            val converted = ExternalCollection(
                "refresh-fixture",
                upstream.toURI().toString(),
                "test",
                "stale cache refresh fixture",
                FetchMethod.Files(listOf("kept.txt", "bqp0.txt"), "lp") { name, text -> listOf("$name-1" to text) },
            )
            val expectedDir = File(cache, "expected").apply { mkdirs() }
            File(expectedDir, "kept-1.lp").writeText("unchanged source\n")
            File(expectedDir, "bqp0-1.lp").writeText("fresh source\n")
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(converted.id, expectedDir), workspace)
            val kept = File(cache, "${converted.id}/kept-1.lp").apply {
                parentFile.mkdirs()
                writeText("unchanged source\n")
            }
            val stale = File(cache, "${converted.id}/bqp0-1.lp").apply {
                parentFile.mkdirs()
                writeText("stale source\n")
            }
            CorpusFiles.compress(kept)
            CorpusFiles.compress(stale)
            val keptRef = ProblemRef(
                "kept-1",
                Format.LP,
                ProblemSource.External(converted, "kept-1.lp"),
                Category.OPTIMIZATION,
                Expected.Unknown,
            )
            val staleRef = ProblemRef(
                "bqp0-1",
                Format.LP,
                ProblemSource.External(converted, "bqp0-1.lp"),
                Category.OPTIMIZATION,
                Expected.Unknown,
            )

            withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to cache.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to "false",
                "klause.bench.materializeInputs" to "false",
            ) {
                assertFailsWith<IllegalArgumentException> { LabInputs.resolve(staleRef, inputOnly = true) }
            }

            val (keptInputs, refreshedInputs) = withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to cache.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to "true",
                "klause.bench.materializeInputs" to "true",
            ) {
                LabInputs.resolve(keptRef, inputOnly = true) to LabInputs.resolve(staleRef, inputOnly = true)
            }

            assertEquals(sha256("unchanged source\n"), keptInputs.single().sha256)
            assertEquals(sha256("fresh source\n"), refreshedInputs.single().sha256)
            assertTrue(kept.isFile)
            assertEquals("unchanged source\n", kept.readText())
            assertTrue(stale.isFile)
            assertEquals("fresh source\n", stale.readText())
        }

    @Test
    fun `declared tree checksum matches sibling-prefix directories independently of hyphen sort order`() =
        withCache { cache ->
            val corpus = File(cache, "corpus")
            val entries = mapOf(
                "col/a/b/c.mzn" to "int: c = 1;\n",
                "col/a/b-1/x.mzn" to "int: x = 2;\n",
            )
            for ((rel, text) in entries) {
                File(corpus, rel).apply { parentFile.mkdirs() }.writeText(text)
            }
            val modelSha = sha256(entries.getValue("col/a/b/c.mzn"))
            val siblingSha = sha256(entries.getValue("col/a/b-1/x.mzn"))
            val inputs = listOf(
                BenchInput(
                    "col/a/b",
                    BenchInputRoot.CORPUS,
                    "include",
                    LabInputs.treeSha256(mapOf("c.mzn" to modelSha)),
                ),
                BenchInput("col/a/b/c.mzn", BenchInputRoot.CORPUS, "model", modelSha),
                BenchInput("col/a/b-1/x.mzn", BenchInputRoot.CORPUS, "dependency", siblingSha),
            )
            val context = BenchContext(cache.toPath(), corpusDirectory = corpus.toPath())

            assertDoesNotThrow {
                LabInputs.verify(BenchCase("hyphen", inputs = inputs), context, cacheDirectory = null)
            }
        }
}
