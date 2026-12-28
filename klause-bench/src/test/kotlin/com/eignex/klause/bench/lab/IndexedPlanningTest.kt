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
import com.eignex.klause.formats.mps.Mps
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchRequest
import com.github.luben.zstd.ZstdOutputStreamNoFinalizer
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.assertDoesNotThrow
import org.junit.jupiter.params.ParameterizedTest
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

        assertFailsWith<IllegalArgumentException> {
            withProperties(cache, declared = true) { ProblemKind.isCop(opb("model.opb")) }
        }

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
    fun `external LP AMPL NL and pure LP MPS selections plan offline with features`() = withCache { cache ->
        withProperties(cache, declared = true) {
            val requests = listOf(
                mapOf("suite" to "qplib", "max" to "2") to "LP",
                mapOf("set" to "minlplib-nlp", "max" to "2") to "AMPL_NL",
                mapOf("suite" to "maros-meszaros", "max" to "2") to "MPS",
                mapOf("set" to "netlib-lp", "max" to "2") to "MPS",
                mapOf("set" to "netlib-infeas", "max" to "2") to "MPS",
                mapOf("set" to "kennington-lp", "max" to "2") to "MPS",
                mapOf("set" to "meszaros-problematic", "max" to "2") to "MPS",
                mapOf("suite" to "meszaros-misc", "max" to "2") to "MPS",
                mapOf("suite" to "meszaros-stochlp", "max" to "2") to "MPS",
                mapOf("set" to "lp", "max" to "6") to "MPS",
                mapOf("set" to "mp-mip", "max" to "4") to "MPS",
                mapOf("set" to "orlib-bqp", "max" to "2") to "LP",
                mapOf("set" to "orlib-pmedcap", "max" to "2") to "MPS",
                mapOf("set" to "orlib-stein", "max" to "2") to "MPS",
                mapOf("set" to "minlp", "max" to "2") to "AMPL_NL",
                mapOf("set" to "nlp", "max" to "2") to "AMPL_NL",
                mapOf("suite" to "miplib2017", "name" to "square47") to "MPS",
                mapOf("set" to "sweep-v8", "suite" to "qplib") to "LP",
                mapOf("set" to "sweep-v8", "suite" to "minlplib") to "AMPL_NL",
                mapOf("set" to "sweep-v8", "suite" to "netlib-lp") to "MPS",
                mapOf("set" to "sweep-v9", "suite" to "orlib-bqp") to "LP",
                mapOf("set" to "sweep-v9", "suite" to "orlib-pmedcap") to "MPS",
                mapOf("set" to "sweep-v9", "suite" to "orlib-stein") to "MPS",
                mapOf("set" to "sweep-v9", "suite" to "meszaros-problematic") to "MPS",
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
            val expectedOffline = listOf(
                "qplib", "minlplib", "maros-meszaros", "netlib-lp", "netlib-infeas",
                "kennington-lp", "meszaros-problematic", "meszaros-misc", "meszaros-stochlp",
                "orlib-bqp", "orlib-pmedcap", "orlib-stein",
            )
            for (id in expectedOffline) {
                assertFalse(File(cache, id).exists(), "offline planning must not materialize '$id'")
            }
        }
    }

    @Test
    fun `sweep v9 and reference v3 PB and MaxSAT additions plan offline with committed indexes`() = withCache { cache ->
        withProperties(cache, declared = true) {
            val requests = listOf(
                mapOf("set" to "reference-v3", "suite" to "pb-comp") to "OPB",
                mapOf("set" to "reference-v3", "suite" to "pb-comp-2025") to "OPB",
                mapOf("set" to "reference-v3", "suite" to "maxsat-unweighted") to "WCNF",
                mapOf("set" to "reference-v3", "suite" to "maxsat-weighted") to "WCNF",
                mapOf("suite" to "satcomp-medium-v1", "max" to "4") to "DIMACS",
            )
            for ((params, expectedFormat) in requests) {
                val cases = KlauseLabSuite.plan(BenchRequest(parameters = params))
                assertTrue(cases.isNotEmpty(), "empty plan for $params")
                for (case in cases) {
                    assertEquals(expectedFormat, case.attributes["format"], case.id)
                    assertEquals(BenchInputRoot.CORPUS, case.inputs.single().root, case.id)
                    assertNotNull(case.inputs.single().sha256, case.id)
                    assertNotNull(case.attributes["themes"], "missing themes for ${case.id}")
                }
            }
        }
    }

    @Test
    fun `miplib2017-lp plans offline with declared inputs and defers relaxation to execution`() = withCache { cache ->
        withSystemProperties(
            "klause.bench.corpusCache" to cache.path,
            "klause.bench.corpus.shared" to "false",
            "klause.bench.declaredInputs" to null,
            "http.proxyHost" to "127.0.0.1",
            "http.proxyPort" to "1",
            "https.proxyHost" to "127.0.0.1",
            "https.proxyPort" to "1",
        ) {
            val request = BenchRequest(parameters = mapOf("suite" to "miplib2017-lp", "name" to "square47"))
            val case = KlauseLabSuite.plan(request).single()
            val model = case.inputs.single()

            assertEquals(BenchInputRoot.CORPUS, model.root)
            assertNotNull(model.sha256)
            assertEquals("relaxation", case.attributes["mpsTransform"])
            assertEquals("arithmetic", case.attributes["structure"])
            assertEquals("LP", case.attributes["logic"])
            assertEquals("mp-lp", case.attributes["themes"])
            assertFalse(File(cache, "miplib2017").exists(), "offline planning must not materialize miplib2017")
            assertFailsWith<IllegalArgumentException> { ReferenceLabSuite.plan(request) }
            assertFailsWith<IllegalArgumentException> { NativeLpSuite.plan(request) }
        }

        val corpus = Files.createDirectories(cache.toPath().resolve("exec-corpus"))
        val mps = corpus.resolve("miplib2017/sample.mps").apply {
            Files.createDirectories(parent)
            Files.writeString(
                this,
                """
                    ROWS
                     N obj
                     L row
                    COLUMNS
                     M0 'MARKER' 'INTORG'
                     x obj 1 row 1
                     M1 'MARKER' 'INTEND'
                    RHS
                     rhs row 1
                    ENDATA
                """.trimIndent() + "\n",
            )
        }
        val transformedDir = Files.createDirectories(cache.toPath().resolve("transformed"))
        val execCase = BenchCase(
            "miplib2017-lp/sample",
            inputs = listOf(BenchInput("miplib2017/sample.mps", BenchInputRoot.CORPUS, "model")),
            attributes = mapOf("mpsTransform" to "relaxation"),
        )
        val context = BenchContext(cache.toPath(), corpusDirectory = corpus)
        val resolved = KlauseLabSuite.resolveModelSource(execCase, context, emptyList()) { transformedDir.toFile() }

        val parsed = Mps.parse(resolved.file.readText())
        assertFalse(parsed.variables.single().integer)
        assertEquals(0.0, parsed.variables.single().lower)
        assertEquals(1.0, parsed.variables.single().upper)
        assertTrue(Mps.parse(Files.readString(mps)).variables.single().integer)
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
