package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.FetchMethod
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.source.CommittedCorpusIndexes
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.bench.source.CorpusIndex
import com.eignex.klause.bench.source.CorpusIndexes
import com.eignex.klause.bench.source.CorpusSelection
import com.eignex.klause.bench.source.ProblemKind
import com.eignex.klause.bench.target.BenchCli
import com.eignex.klause.bench.withSystemProperties
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchInputTrees
import com.eignex.lab.bench.BenchRequest
import com.github.luben.zstd.ZstdOutputStreamNoFinalizer
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.NullSource
import org.junit.jupiter.params.provider.ValueSource
import java.io.ByteArrayOutputStream
import java.io.File
import java.nio.file.Files
import java.security.MessageDigest
import java.util.HexFormat
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IndexedPlanningTest {
    companion object {
        @BeforeAll
        @JvmStatic
        fun initializeCodec() {
            ZstdOutputStreamNoFinalizer(ByteArrayOutputStream(), 1).use { it.write(ByteArray(0)) }
        }
    }

    // Fetching this collection fails at once, so a plan that touches its bytes fails the test.
    private val collection = ExternalCollection(
        "indexed-fixture",
        "unused",
        "test",
        "indexed planning fixture",
        FetchMethod.Tar,
    )

    private val files = mapOf(
        "set/family-a/one.cnf" to "p cnf 1 1\n-1 0\n",
        "set/family-a/two.cnf" to "p cnf 1 1\n1 0\n",
        "set/family-b/three.cnf" to "p cnf 1 2\n1 0\n-1 0\n",
        "set/README" to "not an instance",
    )

    private fun select() = CorpusSelection.select(
        collection,
        CorpusSelection.Layout.Flat("set", "cnf"),
        CorpusSelection.Selection(),
        Category.SAT,
        format = Format.DIMACS,
    )

    @ParameterizedTest
    @ValueSource(strings = ["model", "model:part"])
    fun `planning identifies decoded corpus bytes across zstd encodings`(name: String) =
        withCache { cache ->
            val workspace = File(cache, "workspace").apply { mkdir() }
            val suite = Catalog.dynamicSuites.first { it.id == "smtlib-qflra" }
            val archive = requireNotNull(suite.sourceLayout)
            val relative = "${archive.layout.subDir}/fixture/$name.smt2"
            val packed = File(cache, "${archive.collection.id}/$relative.zst").apply { parentFile.mkdirs() }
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
                val expectedPath = if (':' !in name) "${archive.collection.id}/$relative" else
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
            val archive = requireNotNull(suite.sourceLayout)
            val materialized = File(cache, "materialized")
            val tree = File(materialized, archive.collection.id)
            for (path in listOf("a/one.smt2", "b/two.smt2.zst", "unrelated/other.smt2")) {
                File(tree, "${archive.layout.subDir}/$path").apply { parentFile.mkdirs() }.writeText("fixture")
            }
            val indexed = File(cache, "indexed")
            CorpusIndexes(indexed).save(CorpusIndex.of(archive.collection.id, tree))
            val names = listOf("b/two", "a/one", "missing/three")
            val expected = withProperties(materialized, declared = false) {
                Catalog.uncapped(suite.id).problems.associateBy { it.name }.let { all -> names.mapNotNull(all::get) }
            }
            val actual = withProperties(indexed, declared = true) { Catalog.named(suite.id, names) }
            assertEquals(expected, actual)
            assertFalse(
                File(indexed, archive.collection.id).exists(),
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
    fun `committed OPB selections declare nonportable members offline without fetching`() = withCache { cache ->
        withProperties(cache, declared = true) {
            val pbComp = Catalog.uncapped("pb-comp").problems
            val nonportable = pbComp.filter { ':' in it.name }
            assertTrue(nonportable.isNotEmpty())
            val sample = nonportable.take(2) +
                Catalog.uncapped("pb-comp-wbo").problems.first() +
                Catalog.uncapped("pb07-opb").problems.first() +
                Catalog.uncapped("pb-comp-2025").problems.first()

            for (ref in sample) {
                val inputs = assertNotNull(LabInputs.indexed(ref), "expected offline declared input for ${ref.name}")
                val model = inputs.single()
                assertEquals(BenchInputRoot.CORPUS, model.root)
                assertNotNull(model.sha256)
                assertFalse(':' in model.path)
            }
            assertFalse(File(cache, "pb-comp-2024").exists())
            assertFalse(File(cache, "pb-comp-2025").exists())
            assertFalse(File(cache, "pb07-other").exists())
        }
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `classification reads the indexed kind without fetching the collection`(cop: Boolean) =
        withCache { cache ->
            val kind = if (cop) ProblemKind.COP else ProblemKind.CSP
            val entry = CorpusIndex.Entry("model.opb", sha256("model"), 5, kind)
            CorpusIndexes(cache).save(CorpusIndex(collection.id, listOf(entry)))

            val classified = withProperties(cache, declared = true) { ProblemKind.isCop(opb("model.opb.zst")) }

            assertEquals(cop, classified)
            assertFalse(File(cache, collection.id).exists())
        }

    @Test
    fun `classification fails when neither the index nor a local source gives the kind`() = withCache { cache ->
        CorpusIndexes(cache).save(
            CorpusIndex(collection.id, listOf(CorpusIndex.Entry("model.opb", sha256("model"), 5))),
        )

        val failure = assertFailsWith<IllegalArgumentException> {
            withProperties(cache, declared = true) { ProblemKind.isCop(opb("model.opb")) }
        }

        assertTrue("${collection.id}/model.opb" in failure.message.orEmpty())
        assertFalse(File(cache, collection.id).exists())
    }

    @Test
    fun `classification reads a materialized source that the index does not classify`() = withCache { cache ->
        File(cache, "${collection.id}/model.opb").apply { parentFile.mkdirs() }
            .writeText("min: +1 x1 ;\n+1 x1 >= 1 ;\n")

        assertTrue(withProperties(cache, declared = true) { ProblemKind.isCop(opb("model.opb.zst")) })
    }

    @Test
    fun `committed kinds split the pseudo-Boolean set without corpus bytes`() = withCache { cache ->
        withProperties(cache, declared = true) {
            fun names(kind: String) = BenchCli.selectProblems(mapOf("set" to "pb", "kind" to kind)).map { it.ref.name }

            val (decision, optimization) = names("csp") to names("cop")

            assertTrue(decision.isNotEmpty() && decision.all { "DEC-" in it })
            assertTrue(optimization.isNotEmpty() && optimization.none { "DEC-" in it })
            assertTrue(cache.listFiles().orEmpty().all { it.name.startsWith(".") })
        }
    }

    @Test
    fun `external LP AMPL NL and Mittelmann MPS selections plan offline with features`() = withCache { cache ->
        withProperties(cache, declared = true) {
            val requests = listOf(
                mapOf("set" to "mittelmann-qubo", "max" to "2") to "LP",
                mapOf("set" to "mittelmann-minlp", "max" to "2") to "AMPL_NL",
                mapOf("set" to "mittelmann-qpbench", "max" to "2") to "MPS",
                mapOf("set" to "mittelmann-lpopt", "max" to "2") to "MPS",
                mapOf("set" to "mittelmann-network-lp", "max" to "2") to "MPS",
                mapOf("set" to "mittelmann-milp-path", "max" to "2") to "MPS",
                mapOf("suite" to "miplib2017", "name" to "square47") to "MPS",
                mapOf("set" to "sweep-v4", "suite" to "qplib") to "LP",
                mapOf("set" to "sweep-v4", "suite" to "minlplib") to "AMPL_NL",
                mapOf("set" to "sweep-v4", "suite" to "mittelmann-lp") to "MPS",
            )
            for ((params, expectedFormat) in requests) {
                val cases = KlauseLabSuite.plan(BenchRequest(parameters = params))
                assertTrue(cases.isNotEmpty(), "empty plan for $params")
                for (case in cases) {
                    assertEquals(expectedFormat, case.attributes["format"], case.id)
                    assertEquals(BenchInputRoot.CORPUS, case.inputs.single().root, case.id)
                    assertNotNull(case.inputs.single().sha256, case.id)
                    assertNotNull(case.attributes["structure"], "missing committed structure for ${case.id}")
                    assertNotNull(case.attributes["logic"], "missing committed logic for ${case.id}")
                    assertNotNull(case.attributes["themes"], "missing committed themes for ${case.id}")
                }
            }
            for (id in listOf("qplib", "minlplib", "maros-meszaros", "mittelmann-lp", "mittelmann-network-lp")) {
                assertFalse(File(cache, id).exists(), "offline planning must not materialize '$id'")
            }
        }
    }

    @Test
    fun `a committed index plans offline exactly as the materialized collection`() = withCache { cache ->
        val materialized = File(cache, "materialized").also { File(it, collection.id).let(::write) }
        val workspace = File(cache, "workspace")
        CommittedCorpusIndexes.write(CorpusIndex.of(collection.id, File(materialized, collection.id)), workspace)
        assertEquals(
            CorpusIndex.of(collection.id, File(materialized, collection.id)).files.sortedBy { it.path },
            CommittedCorpusIndexes.load(collection.id, workspace)!!.files,
        )
        val fresh = File(cache, "fresh") // No local index, no mirror and no bytes: only the committed index.
        withSystemProperties("klause.workspace.root" to workspace.path) {
            assertEquals(planned(materialized, declared = false), planned(fresh, declared = true))
        }
        assertFalse(File(fresh, collection.id).exists(), "planning must not fetch the collection")
    }

    @ParameterizedTest
    @NullSource
    @ValueSource(strings = ["false", "true"])
    fun `committed index selection and planning stay offline regardless of declared inputs`(declared: String?) =
        withCache { cache ->
            val materialized = File(cache, "materialized").also { File(it, collection.id).let(::write) }
            val workspace = File(cache, "workspace")
            CommittedCorpusIndexes.write(CorpusIndex.of(collection.id, File(materialized, collection.id)), workspace)
            val fresh = File(cache, "fresh")
            withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to fresh.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to declared,
            ) {
                val selected = select()
                val named = CorpusSelection.named(
                    collection,
                    CorpusSelection.Layout.Flat("set", "cnf"),
                    listOf("family-a/one", "family-b/three"),
                    Category.SAT,
                    Format.DIMACS,
                )
                val inputs = selected.flatMap { LabInputs.resolve(it, inputOnly = true) }

                assertEquals(setOf("family-a/one", "family-a/two", "family-b/three"), selected.map { it.name }.toSet())
                assertEquals(listOf("family-a/one", "family-b/three"), named.map { it.name })
                assertEquals(3, inputs.size)
                assertTrue(inputs.all { it.root == BenchInputRoot.CORPUS && it.sha256 != null })
                assertFalse(File(fresh, collection.id).exists(), "planning must not fetch the collection")
            }
        }

    @ParameterizedTest
    @NullSource
    @ValueSource(strings = ["false"])
    fun `non-flat committed index selection uses the listing view without fetching`(declared: String?) =
        withCache { cache ->
            val materialized = File(cache, "materialized")
            val tree = File(materialized, collection.id)
            File(tree, "minizinc/demo/model.mzn").apply { parentFile.mkdirs() }.writeText("solve satisfy;\n")
            val workspace = File(cache, "workspace")
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(collection.id, tree), workspace)
            val fresh = File(cache, "fresh")
            withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to fresh.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to declared,
            ) {
                val selected = CorpusSelection.select(
                    collection,
                    CorpusSelection.Layout.FlatMzn("minizinc"),
                    CorpusSelection.Selection(),
                    Category.CSP,
                    Format.MINIZINC,
                )

                assertEquals(listOf("demo/model"), selected.map { it.name })
                assertFalse(File(fresh, collection.id).exists(), "selection must not fetch the collection")
            }
        }

    @ParameterizedTest
    @ValueSource(strings = ["maxsat-weighted", "pb-comp"])
    fun `lab planning selects committed collections without fetching when declared inputs are unset`(suite: String) =
        withCache { cache ->
            withSystemProperties(
                "klause.bench.corpusCache" to cache.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to null,
                "http.proxyHost" to "127.0.0.1",
                "http.proxyPort" to "1",
                "https.proxyHost" to "127.0.0.1",
                "https.proxyPort" to "1",
            ) {
                val cases = KlauseLabSuite.plan(BenchRequest(parameters = mapOf("suite" to suite, "max" to "2")))

                assertEquals(2, cases.size)
                for (case in cases) {
                    val model = case.inputs.single()
                    assertEquals(BenchInputRoot.CORPUS, model.root, case.id)
                    assertNotNull(model.sha256, case.id)
                }
                assertFalse(File(cache, "mse24-exact-weighted").exists())
                assertFalse(File(cache, "pb-comp-2024").exists())
            }
        }

    @ParameterizedTest
    @NullSource
    @ValueSource(strings = ["false", "true"])
    fun `an index view is used while the bytes are absent and bypassed once materialized`(declared: String?) =
        withCache { cache ->
            CorpusIndexes(cache).save(CorpusIndex(collection.id, emptyList()))
            assertTrue(
                withSystemProperties(
                    "klause.bench.corpusCache" to cache.path,
                    "klause.bench.declaredInputs" to declared,
                ) { CorpusFetcher.indexed(collection) } != null,
            )
            write(File(cache, collection.id))
            assertEquals(
                null,
                withSystemProperties(
                    "klause.bench.corpusCache" to cache.path,
                    "klause.bench.declaredInputs" to declared,
                ) { CorpusFetcher.indexed(collection) },
            )
        }

    @Test
    fun `offline MiniZinc planning declares model data dependencies and include trees without corpus bytes`() =
        withCache { cache ->
            val mznCollection = ExternalCollection(
                "hakank",
                "unused",
                "test",
                "MiniZinc indexed planning fixture",
                FetchMethod.GitClone(),
                includeDirs = listOf("minizinc/lib"),
            )
            val materialized = File(cache, "materialized")
            val tree = File(materialized, mznCollection.id)
            File(tree, "minizinc/fam/model.mzn").apply { parentFile.mkdirs() }.writeText(
                """
                include "globals.mzn";
                include "helper.mzn";
                include "shared.mzn";
                solve satisfy;
                """.trimIndent(),
            )
            File(tree, "minizinc/fam/model.dzn").writeText("n = 3;\n")
            File(tree, "minizinc/fam/helper.mzn").writeText("int: h = 1;\n")
            File(tree, "minizinc/fam/unrelated.mzn").writeText("solve satisfy;\n")
            File(tree, "minizinc/lib/shared.mzn").apply { parentFile.mkdirs() }.writeText("int: s = 2;\n")
            File(tree, "minizinc/lib/unused.mzn").writeText("int: u = 3;\n")
            val workspace = File(cache, "workspace")
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(mznCollection.id, tree), workspace)

            val withIncludes = ProblemRef(
                "fam/model",
                Format.MINIZINC,
                ProblemSource.External(mznCollection, "minizinc/fam/model.mzn"),
                Category.CSP,
                Expected.Unknown,
                data = ProblemSource.External(mznCollection, "minizinc/fam/model.dzn"),
            )
            val standalone = ProblemRef(
                "fam/unrelated",
                Format.MINIZINC,
                ProblemSource.External(mznCollection, "minizinc/fam/unrelated.mzn"),
                Category.CSP,
                Expected.Unknown,
            )
            val fresh = File(cache, "fresh")
            withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to fresh.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to "true",
                "klause.bench.declaredTrees" to "true",
            ) {
                val inputs = LabInputs.resolve(withIncludes, inputOnly = true)
                val pathsByRole = inputs.groupBy({ it.role }, { it.path })
                assertEquals(listOf("hakank/minizinc/fam/model.mzn"), pathsByRole["model"])
                assertEquals(listOf("hakank/minizinc/fam/model.dzn"), pathsByRole["data"])
                assertEquals(
                    listOf("hakank/minizinc/fam/helper.mzn", "hakank/minizinc/lib/shared.mzn"),
                    pathsByRole["dependency"],
                )
                assertEquals(
                    listOf("hakank/minizinc/fam", "hakank/minizinc/lib"),
                    pathsByRole["include"],
                )
                assertTrue(inputs.all { it.root == BenchInputRoot.CORPUS && it.sha256 != null })
                val trees = LabInputs.declaredTrees(BenchCase("fixture", inputs = inputs))
                assertEquals(setOf("hakank/minizinc/fam", "hakank/minizinc/lib"), trees.keys.map { it.path }.toSet())
                assertEquals(
                    setOf("model.mzn", "model.dzn", "helper.mzn"),
                    trees.entries.single { it.key.path == "hakank/minizinc/fam" }.value.keys,
                )
                assertEquals(
                    setOf("shared.mzn"),
                    trees.entries.single { it.key.path == "hakank/minizinc/lib" }.value.keys,
                )

                val standaloneInputs = LabInputs.resolve(standalone, inputOnly = true)
                assertEquals(
                    listOf("hakank/minizinc/fam"),
                    standaloneInputs.filter { it.role == "include" }.map { it.path },
                )
                assertTrue(standaloneInputs.none { it.role == "dependency" })
                assertFalse(File(fresh, mznCollection.id).exists())
            }

            // Without declaredTrees on a locally materialized collection, planning keeps undeclared include dirs.
            withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to materialized.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to "false",
                "klause.bench.declaredTrees" to "false",
            ) {
                val inputs = LabInputs.resolve(withIncludes, inputOnly = true)
                assertTrue(inputs.filter { it.role == "include" }.all { it.sha256 == null })
            }

            // An index without the includes column must not silently drop MiniZinc dependencies.
            val legacyWorkspace = File(cache, "legacy-workspace")
            CommittedCorpusIndexes.write(CorpusIndex.of(mznCollection.id, tree), legacyWorkspace)
            withSystemProperties(
                "klause.workspace.root" to legacyWorkspace.path,
                "klause.bench.corpusCache" to fresh.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to "true",
                "klause.bench.declaredTrees" to "true",
            ) {
                assertEquals(null, LabInputs.indexed(withIncludes, inputOnly = true))
            }
        }

    @ParameterizedTest
    @CsvSource(
        "mzn-bench,mzn-challenge,2010/bacp/bacp-1,mzn-challenge/2010/bacp/curriculum.mzn.model",
        "hakank,hakank,crossword3/crossword3_0," +
            "hakank/minizinc/lib/crossword3.mzn|hakank/minizinc/lib/crossword3_words_all.dzn",
        "libminizinc-tests,libminizinc-tests,regression/test_bug218," +
            "libminizinc-tests/tests/spec/unit/regression/test_bug218_inc.mzn",
    )
    fun `committed MiniZinc suites plan offline through the reference adapter without network access`(
        suite: String,
        collectionId: String,
        name: String,
        expectedDepsSpec: String,
    ) = withCache { cache ->
        val expectedDeps = expectedDepsSpec.split('|')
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
            val case = ReferenceLabSuite.plan(
                BenchRequest(parameters = mapOf("suite" to suite, "name" to name)),
            ).single()
            assertEquals("MINIZINC", case.attributes["format"], case.id)
            assertEquals(expectedDeps, case.inputs.filter { it.role == "dependency" }.map { it.path }, case.id)
            assertTrue(case.inputs.none { it.role == "compiler" }, case.id)
            assertTrue(case.inputs.all { it.root == BenchInputRoot.CORPUS && it.sha256 != null }, case.id)
            val trees = LabInputs.declaredTrees(case)
            assertTrue(trees.isNotEmpty(), case.id)
            assertEquals(case.inputs.filter { it.role == "include" }.toSet(), trees.keys, case.id)
            assertFalse(
                File(cache, collectionId).exists(),
                "offline MiniZinc planning must not materialize '$collectionId'",
            )
        }
    }

    @Test
    fun `offline MiniZinc CLI planning includes the local compiler runtime alongside declared corpus trees`() =
        withCache { cache ->
            val mznCollection = ExternalCollection(
                "mzn-cli-fixture",
                "unused",
                "test",
                "MiniZinc CLI fixture",
                FetchMethod.GitClone(),
            )
            val materialized = File(cache, "materialized")
            val tree = File(materialized, mznCollection.id)
            File(tree, "fam/model.mzn").apply { parentFile.mkdirs() }.writeText("solve satisfy;\n")
            val workspace = File(cache, "workspace")
            CommittedCorpusIndexes.write(CommittedCorpusIndexes.fromSources(mznCollection.id, tree), workspace)
            val runtimeBin = File(workspace, "${LabInputs.RUNTIME}/bin/minizinc").apply {
                parentFile.mkdirs()
                writeText("#!/bin/sh\n")
                setExecutable(true)
            }
            val ref = ProblemRef(
                "fam/model",
                Format.MINIZINC,
                ProblemSource.External(mznCollection, "fam/model.mzn"),
                Category.CSP,
                Expected.Unknown,
            )
            val fresh = File(cache, "fresh")
            withSystemProperties(
                "klause.workspace.root" to workspace.path,
                "klause.bench.corpusCache" to fresh.path,
                "klause.bench.corpus.shared" to "false",
                "klause.bench.declaredInputs" to "true",
                "klause.bench.declaredTrees" to "true",
            ) {
                val inputs = LabInputs.resolve(ref, inputOnly = false)
                val compiler = inputs.single { it.role == "compiler" }
                assertEquals(BenchInputRoot.SOURCE, compiler.root)
                assertEquals(LabInputs.RUNTIME, compiler.path)
                assertEquals(null, compiler.sha256)
                assertTrue(runtimeBin.canExecute())
                val include = inputs.single { it.role == "include" }
                assertEquals(BenchInputRoot.CORPUS, include.root)
                assertEquals(
                    BenchInputTrees.sha256(mapOf("model.mzn" to sha256("solve satisfy;\n"))),
                    include.sha256,
                )
                assertFalse(File(fresh, mznCollection.id).exists())
            }
        }

    private fun opb(path: String) = ProblemRef(
        "model",
        Format.OPB,
        ProblemSource.External(collection, path),
        Category.OPTIMIZATION,
        Expected.Unknown,
    )

    private fun planned(cache: File, declared: Boolean): List<BenchInput> = withProperties(cache, declared) {
        select().flatMap { LabInputs.resolve(it, inputOnly = true) }
    }

    private fun write(collectionRoot: File) {
        for ((path, text) in files) File(collectionRoot, path).apply { parentFile.mkdirs() }.writeText(text)
    }

    private fun sha256(text: String) =
        HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(text.toByteArray()))

    private fun <T> withProperties(cache: File, declared: Boolean, block: () -> T): T = withSystemProperties(
        "klause.bench.corpusCache" to cache.path,
        "klause.bench.declaredInputs" to declared.toString(),
        block = block,
    )

    private fun withCache(block: (File) -> Unit) {
        val root = Files.createTempDirectory("indexed-planning").toFile()
        try {
            block(root)
        } finally {
            root.deleteRecursively()
        }
    }
}
