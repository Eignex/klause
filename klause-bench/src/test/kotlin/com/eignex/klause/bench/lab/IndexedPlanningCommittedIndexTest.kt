package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.source.CommittedCorpusIndexes
import com.eignex.klause.bench.source.CorpusFetcher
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
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.NullSource
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IndexedPlanningCommittedIndexTest {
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

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `miplib2017-csp declares the original model without corpus bytes`(declared: Boolean) = withCache { cache ->
        val request = BenchRequest(parameters = mapOf("suite" to "miplib2017-csp", "name" to "square47"))
        val entry = assertNotNull(CommittedCorpusIndexes.load("miplib2017")?.entry("square47.mps"))

        val case = withProperties(cache, declared) {
            KlauseLabSuite.plan(request) { ref, inputOnly ->
                // Stop before the download fallback if the model cannot be declared.
                assertNotNull(LabInputs.indexed(ref, inputOnly))
            }.single()
        }

        assertEquals(
            BenchInput("miplib2017/${entry.path}", BenchInputRoot.CORPUS, "model", entry.sha256),
            case.inputs.single(),
        )
        assertEquals("feasibility", case.attributes["mpsTransform"])
        assertEquals("CSP", case.attributes["category"])
        assertFalse(File(cache, "miplib2017").exists())
    }

    @Test
    fun `materialized feasibility plans keep the original model hash`() = withCache { cache ->
        val source = """
            ROWS
             N cost
             L cap
            COLUMNS
             x cost 5 cap 1
            ENDATA
        """.trimIndent() + "\n"
        val file = File(cache, "${collection.id}/sample.mps").apply { parentFile.mkdirs() }
        file.writeText(source)
        val model = ProblemSource.MpsFeasibility(ProblemSource.External(collection, file.name))
        val ref = ProblemRef("sample", Format.MPS, model, Category.CSP, Expected.Unknown)

        val input = withProperties(cache, declared = false) { LabInputs.resolve(ref).single() }

        assertEquals(BenchInput("${collection.id}/sample.mps", BenchInputRoot.CORPUS, "model", sha256(source)), input)
    }

    @Test
    fun `worker removes the objective only in its private feasibility model`() = withCache { cache ->
        val source = """
            ROWS
             N cost
             L cap
            COLUMNS
             x cost 5 cap 2
            RHS
             rhs cap 4
            BOUNDS
             UI bound x 3
            ENDATA
        """.trimIndent()
        val file = File(cache, "sample.mps").apply { writeText(source) }
        val case = BenchCase(
            "miplib2017-csp/sample",
            inputs = listOf(BenchInput(file.name, BenchInputRoot.CORPUS, "model", sha256(source))),
            attributes = mapOf("mpsTransform" to "feasibility"),
        )
        val context = BenchContext(cache.toPath(), corpusDirectory = cache.toPath())
        val directory = File(cache, "transformed")

        val resolved = KlauseLabSuite.resolveModelSource(case, context, emptyList()) { directory }

        assertEquals(directory.canonicalFile, resolved.file.parentFile.canonicalFile)
        val model = Mps.parse(resolved.file.readText())
        assertTrue(model.objective.indices.isEmpty())
        assertEquals(Mps.parse(source).variables, model.variables)
        assertEquals(4.0, model.constraints.single().upper)
        assertEquals(listOf(2.0), model.constraints.single().coeffs.toList())
        LabInputs.verify(case, context, cacheDirectory = null)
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

    private fun opb(path: String) = ProblemRef(
        "model",
        Format.OPB,
        ProblemSource.External(collection, path),
        Category.OPTIMIZATION,
        Expected.Unknown,
    )
}
