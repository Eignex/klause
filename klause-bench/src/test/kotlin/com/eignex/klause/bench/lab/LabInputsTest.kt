package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.source.CorpusCache
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.withSystemProperties
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchInputTrees
import com.eignex.lab.bench.BenchRequest
import com.github.luben.zstd.ZstdOutputStreamNoFinalizer
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import java.io.ByteArrayOutputStream
import java.io.File
import java.nio.file.Files
import java.nio.file.Path
import java.security.MessageDigest
import java.util.HexFormat
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class LabInputsTest {
    companion object {
        @BeforeAll
        @JvmStatic
        fun warmUp() {
            ZstdOutputStreamNoFinalizer(ByteArrayOutputStream(), 1).use { it.write(ByteArray(0)) }
            Catalog.dynamicSuites
        }
    }

    @ParameterizedTest
    @CsvSource(
        "argmax,62060d189d8d76561ad44f9ad64e7ab5275ab78b85da1d25e33bb1edc959a573",
        "bin_packing,5c53902b47e6b31ced58beae5fa38a64364ccd900db35b3acc6d95f185604314",
        "connected,8a80fa9b17d409949df5b0a407f283257b60de06c7cdeede0671f7f2884d1653",
        "diffn_nonstrict_k,4d25d2f98703c1370a405b86182ca6b9b49804aca38683386b5ab5ba5f04dc7b",
        "graph_coloring,c893e0eee1a53155b59ab069198704b10dffa7175e3c8bc43d36a52de5917bd2",
        "latin_square,c90897e5b3076dba985a73abfa82c1350add7feddd6c8c1be3bd7b4e527ece37",
        "magic_square,0aedd7ac5742b6f650244b5157c96978034b390f4572614854d957fa1cde919d",
        "queens,661c79062ccf03dd4cd5ec29c94e2a8360f2bb702f748f5f9cc5a7fe6383193f",
        "send_more_money,1e9c0721684a133195f76333842f23850e5ba456b779c79e019eba87a3ace763",
        "sudoku,214886a9a6f69373af468185afb92f94b933387213196ef564ab5317e5413290",
        "zero_one_knapsack,d763322febf3d75574c902318c58b6436f24403c900bca90c0d4888145ec42d3",
    )
    fun `smoke selection retains original bytes under isolated filenames`(name: String, sha256: String) {
        val request = BenchRequest(parameters = mapOf(
            "suite" to "mzn-smoke", "name" to name, "input-only" to "true",
        ))

        val case = KlauseLabSuite.plan(request).single()
        val model = case.inputs.single { it.role == "model" }

        assertEquals("mzn-smoke", case.attributes["suite"])
        assertEquals(name, case.attributes["problem"])
        assertEquals("klause-mzn-lib/test-models/klause-test-$name.mzn", model.path)
        assertEquals(BenchInputRoot.SOURCE, model.root)
        assertEquals(sha256, model.sha256)
    }

    @Test
    fun `smoke include directories contain only namespaced diagnostic models`() {
        val request = BenchRequest(parameters = mapOf(
            "suite" to "mzn-smoke", "name" to "argmax", "input-only" to "true",
        ))

        val case = KlauseLabSuite.plan(request).single()
        val include = case.inputs.single { it.role == "include" }
        val directory = CorpusFetcher.workspaceRoot().resolve(include.path)
        val models = directory.listFiles().orEmpty().filter { it.extension == "mzn" }

        assertTrue(models.isNotEmpty())
        assertTrue(models.all { it.name.startsWith("klause-test-") })
        assertEquals(listOf("globals.mzn"), LabInputs.includeNames(
            CorpusFetcher.workspaceRoot().resolve(case.inputs.single { it.role == "model" }.path).readText(),
        ))
    }

    @ParameterizedTest
    @CsvSource(
        "model with spaces.cnf,false,CORPUS",
        "normalized-ppp:1-12.cnf,false,CORPUS",
        "directory:one/model.cnf,false,CORPUS",
        "normalized-ppp:1-12.cnf,true,SOURCE",
    )
    fun `nonportable inputs resolve to portable staged files under their own root`(
        name: String,
        inSource: Boolean,
        expectedRoot: BenchInputRoot,
        @TempDir root: Path,
    ) {
        val source = Files.createDirectory(root.resolve("source"))
        val corpus = Files.createDirectory(root.resolve("corpus"))
        val linked = Files.createSymbolicLink(root.resolve("linked corpus"), corpus)
        val originalRoot = if (inSource) source else corpus
        val original = originalRoot.resolve(name)
        Files.createDirectories(original.parent)
        Files.writeString(original, "p cnf 1 1\n1 0\n")
        withSystemProperties(
            "klause.workspace.root" to source.toString(),
            "klause.bench.corpusCache" to linked.toString(),
        ) {
            val resolvedFile = if (inSource) original else linked.resolve(name)
            val ref = ProblemRef(
                "model", Format.DIMACS,
                ProblemSource.Prepared(resolvedFile.toFile()),
                Category.SAT, Expected.Unknown,
            )

            val inputs = LabInputs.resolve(ref)

            val input = inputs.single()
            val context = BenchContext(root, worktree = source, corpusDirectory = corpus)
            assertEquals(expectedRoot, input.root)
            assertTrue(':' !in input.path)
            assertTrue(input.path.endsWith(original.fileName.toString().replace(':', '_')))
            assertContentEquals(Files.readAllBytes(original), Files.readAllBytes(LabInputs.path(input, context)))
            assertEquals(inputs, LabInputs.resolve(ref))
            if (':' in name) {
                Files.writeString(LabInputs.path(input, context), "corrupt")
                assertEquals(inputs, LabInputs.resolve(ref))
                assertContentEquals(Files.readAllBytes(original), Files.readAllBytes(LabInputs.path(input, context)))
            }
        }
    }

    @Test
    fun `accepted packed inputs verify against their recorded stored hash`(@TempDir corpus: Path) {
        val packed = corpus.resolve("model.cnf.zst")
        val model = "p cnf 1 1\n1 0\n".encodeToByteArray()
        ZstdOutputStreamNoFinalizer(Files.newOutputStream(packed), 1).use { it.write(model) }
        val stored = Files.readAllBytes(packed)
        val sha256 = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(stored))
        val input = BenchInput("model.cnf.zst", BenchInputRoot.CORPUS, "model", sha256)
        val accepted = BenchCase("accepted", inputs = listOf(input))
        val context = BenchContext(corpus, corpusDirectory = corpus)

        LabInputs.verify(accepted, context, cacheDirectory = null)

        ZstdOutputStreamNoFinalizer(Files.newOutputStream(packed), 1).setChecksum(true).use { it.write(model) }
        assertFailsWith<IllegalArgumentException> { LabInputs.verify(accepted, context, cacheDirectory = null) }
    }

    @ParameterizedTest
    @CsvSource("compiler,true", "include,false")
    fun `only compiler identities are shared within a plan and execution checks changed trees`(
        role: String,
        shared: Boolean,
        @TempDir root: Path,
    ) {
        withSystemProperties("klause.workspace.root" to root.toString()) {
            val directory = Files.createDirectory(root.resolve("runtime"))
            val file = directory.resolve("tool")
            Files.writeString(file, "original")
            val inputs = listOf(BenchInput("runtime", BenchInputRoot.SOURCE, role))
            val compilerTrees = mutableMapOf<Path, String>()
            val original = LabInputs.treeHashes(inputs, compilerTrees)
            val frozen = BenchCase("fixture", inputs = inputs, attributes = original)
            val context = BenchContext(root, worktree = root)
            LabInputs.verify(frozen, context)

            Files.writeString(file, "changed")
            val repeated = LabInputs.treeHashes(inputs, compilerTrees)

            assertEquals(shared, original == repeated)
            assertNotEquals(original, LabInputs.treeHashes(inputs))
            assertFailsWith<IllegalArgumentException> { LabInputs.verify(frozen, context) }
        }
    }

    @Test
    fun `cached input trees retain exact digests and detect changed membership`(@TempDir root: Path) {
        val inputs = Files.createDirectory(root.resolve("inputs"))
        Files.writeString(inputs.resolve("original"), "source")
        val cache = root.resolve("checksums")
        val fresh = LabInputs.treeHash(inputs, null)
        assertEquals(fresh, LabInputs.treeHash(inputs, cache))
        assertEquals(fresh, LabInputs.treeHash(inputs, cache))

        val added = Files.writeString(inputs.resolve("added"), "extra")
        val changed = LabInputs.treeHash(inputs, cache)
        Files.delete(added)

        assertNotEquals(fresh, changed)
        assertEquals(fresh, LabInputs.treeHash(inputs, cache))
    }

    @Test
    fun `materialized planning updates corpus cache accounting incrementally without rewalking the collection`(
        @TempDir root: Path,
    ) {
        val workspace = Files.createDirectory(root.resolve("workspace"))
        val corpus = Files.createDirectory(root.resolve("corpus"))
        val suite = Catalog.dynamicSuites.first { it.id == "smtlib-qflra" }
        val archive = requireNotNull(suite.sourceLayout)
        val fixtureDir = corpus.resolve("${archive.collection.id}/${archive.layout.subDir}/fixture")
        Files.createDirectories(fixtureDir)
        val sources = mapOf(
            "a.smt2" to "(set-logic QF_LRA) (assert true) (check-sat)\n",
            "b.smt2" to "(set-logic QF_LRA) (assert false) (check-sat)\n",
            "c.smt2" to "(set-logic QF_LRA) (assert (= 1 1)) (check-sat)\n",
        )
        for ((name, text) in sources) {
            ZstdOutputStreamNoFinalizer(Files.newOutputStream(fixtureDir.resolve("$name.zst")), 1).use {
                it.write(text.encodeToByteArray())
            }
        }
        val idle = File(corpus.toFile(), "idle/fam/model.cnf").apply {
            parentFile.mkdirs()
            writeBytes(ByteArray(100))
        }
        val seedCache = CorpusCache(corpus.toFile(), capBytes = null, clock = { 1L }).apply {
            markUsed("idle")
            recordSize("idle")
            recordSize(archive.collection.id)
        }
        val baseline = seedCache.collections().sumOf { it.bytes }
        Files.write(corpus.resolve("${archive.collection.id}/untracked.bin"), ByteArray(10_000))
        val request = BenchRequest(parameters = mapOf("suite" to suite.id, "name" to "fixture/*", "per-family" to "10"))

        withSystemProperties(
            "klause.workspace.root" to workspace.toString(),
            "klause.bench.corpusCache" to corpus.toString(),
            "klause.bench.corpus.shared" to "false",
            "klause.bench.declaredInputs" to "false",
        ) {
            val cases = KlauseLabSuite.plan(request)
            assertEquals(3, cases.size)
            val unpackedBytes = sources.values.sumOf { it.encodeToByteArray().size.toLong() }
            val pinned = mutableSetOf(archive.collection.id)
            val atCap = CorpusCache(corpus.toFile(), capBytes = baseline + unpackedBytes, inUse = pinned).enforce()
            assertTrue(atCap.evicted.isEmpty())
            assertTrue(idle.isFile)

            KlauseLabSuite.plan(request)
            val stillAtCap = CorpusCache(corpus.toFile(), capBytes = baseline + unpackedBytes, inUse = pinned).enforce()
            assertTrue(stillAtCap.evicted.isEmpty())

            val overCap = CorpusCache(corpus.toFile(), capBytes = baseline + unpackedBytes - 1L, inUse = pinned)
                .enforce()
            assertEquals(listOf("idle"), overCap.evicted.map { it.id })
        }
    }

    @Test
    fun `materialized planning batches portable staging cache updates and cap enforcement`(@TempDir root: Path) {
        val workspace = Files.createDirectory(root.resolve("workspace"))
        val corpus = Files.createDirectory(root.resolve("corpus"))
        val suite = Catalog.dynamicSuites.first { it.id == "smtlib-qflra" }
        val archive = requireNotNull(suite.sourceLayout)
        val fixtureDir = corpus.resolve("${archive.collection.id}/${archive.layout.subDir}/fixture")
        Files.createDirectories(fixtureDir)
        val sources = mapOf(
            "case:1.smt2" to "(set-logic QF_LRA) (assert true) (check-sat)\n",
            "case:2.smt2" to "(set-logic QF_LRA) (assert false) (check-sat)\n",
        )
        for ((name, text) in sources) {
            ZstdOutputStreamNoFinalizer(Files.newOutputStream(fixtureDir.resolve("$name.zst")), 1).use {
                it.write(text.encodeToByteArray())
            }
        }
        val idle = File(corpus.toFile(), "idle/fam/model.cnf").apply {
            parentFile.mkdirs()
            writeBytes(ByteArray(500))
        }
        File(corpus.toFile(), "${LabInputs.PORTABLE_CORPUS_DIR}/seed.bin").apply {
            parentFile.mkdirs()
            writeBytes(ByteArray(10))
        }
        val seedCache = CorpusCache(corpus.toFile(), capBytes = null, clock = { 1L }).apply {
            markUsed("idle")
            recordSize("idle")
            recordSize(archive.collection.id)
            recordSize(LabInputs.PORTABLE_CORPUS_DIR)
        }
        val baseline = seedCache.collections().sumOf { it.bytes }
        File(corpus.toFile(), "${LabInputs.PORTABLE_CORPUS_DIR}/untracked.bin").writeBytes(ByteArray(10_000))
        val request = BenchRequest(parameters = mapOf("suite" to suite.id, "name" to "fixture/*", "per-family" to "10"))

        withSystemProperties(
            "klause.workspace.root" to workspace.toString(),
            "klause.bench.corpusCache" to corpus.toString(),
            "klause.bench.corpus.shared" to "false",
            "klause.bench.corpus.maxGb" to "0.000005",
            "klause.bench.declaredInputs" to "false",
        ) {
            val cases = KlauseLabSuite.plan(request)

            assertEquals(2, cases.size)
            assertTrue(idle.isFile)
            val stagedBytes = cases.sumOf { case ->
                val plain = corpus.resolve(case.inputs.single().path)
                val packed = corpus.resolve("${case.inputs.single().path}.zst")
                Files.size(plain) + Files.size(packed)
            }
            val pinned = mutableSetOf(archive.collection.id, LabInputs.PORTABLE_CORPUS_DIR)
            val atCap = CorpusCache(corpus.toFile(), capBytes = baseline + stagedBytes, inUse = pinned).enforce()
            assertTrue(atCap.evicted.isEmpty())
            ZstdOutputStreamNoFinalizer(Files.newOutputStream(fixtureDir.resolve("case:3.smt2.zst")), 1).use {
                it.write("(set-logic QF_LRA) (assert (= 2 2)) (check-sat)\n".encodeToByteArray())
            }
            withSystemProperties("klause.bench.corpus.maxGb" to "0.0000004") {
                KlauseLabSuite.plan(request)
            }
            assertFalse(idle.parentFile.parentFile.exists())
        }
    }

    @Test
    fun `verify accepts a declared MiniZinc include tree and rejects mismatched tree or member bytes`(
        @TempDir corpus: Path,
    ) {
        val dir = Files.createDirectories(corpus.resolve("col/problem"))
        val modelBytes = """
            include "helper.mzn";
            solve satisfy;
        """.trimIndent().encodeToByteArray()
        val helperBytes = "var 1..2: x;\n".encodeToByteArray()
        Files.write(dir.resolve("model.mzn"), modelBytes)
        Files.write(dir.resolve("helper.mzn"), helperBytes)
        Files.writeString(dir.resolve("unrelated.mzn"), "solve satisfy;\n")
        fun sha(bytes: ByteArray) = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes))
        val model = BenchInput("col/problem/model.mzn", BenchInputRoot.CORPUS, "model", sha(modelBytes))
        val helper = BenchInput("col/problem/helper.mzn", BenchInputRoot.CORPUS, "dependency", sha(helperBytes))
        val tree = BenchInputTrees.declare("col/problem", listOf(model, helper), BenchInputRoot.CORPUS, "include")
        val context = BenchContext(corpus, corpusDirectory = corpus)

        LabInputs.verify(BenchCase("valid", inputs = listOf(model, tree, helper)), context, cacheDirectory = null)

        val wrongTree = tree.copy(sha256 = "0".repeat(64))
        assertFailsWith<IllegalArgumentException> {
            LabInputs.verify(BenchCase("wrong-tree", inputs = listOf(model, wrongTree, helper)), context, null)
        }
        Files.writeString(dir.resolve("helper.mzn"), "var 1..3: x;\n")
        assertFailsWith<IllegalArgumentException> {
            LabInputs.verify(BenchCase("changed-dep", inputs = listOf(model, tree, helper)), context, null)
        }
    }
}
