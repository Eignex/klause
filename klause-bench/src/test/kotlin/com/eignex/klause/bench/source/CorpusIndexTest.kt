package com.eignex.klause.bench.source

import com.github.luben.zstd.ZstdOutputStreamNoFinalizer
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import java.nio.file.FileSystemException
import java.security.MessageDigest
import java.util.HexFormat
import java.util.concurrent.CyclicBarrier
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse

class CorpusIndexTest {
    @Test
    fun `source capture retains only selected bytes beside the complete collection index`(@TempDir root: File) {
        val cache = File(root, "cache")
        val tree = File(cache, "fixture").apply { mkdirs() }
        val model = File(tree, "model.cnf").apply { writeText("selected original") }
        File(tree, "other.cnf").writeText("unselected original")
        val selection = File(root, "selection.jsonl").apply {
            writeText(buildJsonObject {
                put("collection", "fixture")
                put("problem", "model")
                put("model", model.absolutePath)
            }.toString() + "\n")
        }
        val output = File(root, "output")

        CommittedCorpusIndexes.capture(cache, output, selection)

        assertEquals("selected original", File(output, "inputs/fixture/model.cnf").readText())
        assertFalse(File(output, "inputs/fixture/other.cnf").exists())
        val index = requireNotNull(CommittedCorpusIndexes.load("fixture", output))
        assertEquals(listOf("model.cnf", "other.cnf"), index.files.map { it.path })
        val entry = requireNotNull(index.entry("model.cnf"))
        assertEquals("fixture\tmodel\t${entry.sha256}\t${entry.bytes}\tinputs/fixture/model.cnf\n",
            File(output, "selected-source-hashes.tsv").readText())
    }

    @Test
    fun `source capture refuses a selected path outside its collection`(@TempDir root: File) {
        val cache = File(root, "cache")
        val tree = File(cache, "fixture").apply { mkdirs() }
        File(tree, "model.cnf").writeText("original")
        val outside = File(root, "outside.cnf").apply { writeText("outside") }
        val selection = File(root, "selection.jsonl").apply {
            writeText(buildJsonObject {
                put("collection", "fixture")
                put("problem", "model")
                put("model", outside.absolutePath)
            }.toString() + "\n")
        }

        assertFailsWith<IllegalArgumentException> {
            CommittedCorpusIndexes.capture(cache, File(root, "output"), selection)
        }
    }

    @Test
    fun `committed indexes should keep the kind of each source across regeneration`(@TempDir root: File) {
        val cache = File(root, "cache")
        val tree = File(cache, "fixture").apply { mkdirs() }
        val workspace = File(root, "workspace")
        File(tree, "cost.opb").writeText("min: +1 x1 ;\n+1 x1 >= 1 ;\n")
        File(tree, "plain.opb").writeText("+1 x1 >= 1 ;\n")
        File(tree, "notes.txt").writeText("min: not a model\n")

        CommittedCorpusIndexes.main(arrayOf(cache.path, workspace.path, "fixture"))
        CommittedCorpusIndexes.main(arrayOf(cache.path, workspace.path, "fixture"))

        val index = requireNotNull(CommittedCorpusIndexes.load("fixture", workspace))
        assertEquals(
            mapOf("cost.opb" to ProblemKind.COP, "notes.txt" to null, "plain.opb" to ProblemKind.CSP),
            index.files.associate { it.path to it.kind },
        )
    }

    @ParameterizedTest
    @ValueSource(ints = [1, 12])
    fun `input indexes retain original bytes across compressed encodings`(level: Int, @TempDir root: File) {
        val bytes = "original source bytes\n".encodeToByteArray()
        root.resolve("model.cnf").writeText("stale plain sibling")
        ZstdOutputStreamNoFinalizer(root.resolve("model.cnf.zst").outputStream(), level)
            .setChecksum(level == 12)
            .use { it.write(bytes) }

        val index = CommittedCorpusIndexes.fromSources("fixture", root)

        assertEquals(
            listOf(CorpusIndex.Entry(
                "model.cnf", HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes)),
                bytes.size.toLong(),
            )),
            index.files,
        )
    }

    @Test
    fun `regenerating an index preserves the packed identity for the same decoded bytes`(@TempDir root: File) {
        val cache = File(root, "cache")
        val tree = File(cache, "fixture").apply { mkdirs() }
        val workspace = File(root, "workspace")
        val packed = File(tree, "model.cnf.zst")
        val bytes = "original source bytes\n".encodeToByteArray()
        ZstdOutputStreamNoFinalizer(packed.outputStream(), 1).use { it.write(bytes) }
        val stored = CorpusIndex.of("fixture", tree)
        val decoded = CommittedCorpusIndexes.fromSources("fixture", tree)
        CommittedCorpusIndexes.write(decoded.copy(files = decoded.files + stored.files), workspace)
        ZstdOutputStreamNoFinalizer(packed.outputStream(), 1).setChecksum(true).use { it.write(bytes) }

        CommittedCorpusIndexes.main(arrayOf(cache.path, workspace.path, "fixture"))

        assertEquals(decoded.files + stored.files, CommittedCorpusIndexes.load("fixture", workspace)?.files)
    }

    @Test
    fun `an index lists what the pack holds and survives its wire form`(@TempDir root: File) {
        File(root, "nested").mkdirs()
        File(root, "nested/model.opb.zst").writeText("model")
        File(root, "README").writeText("readme")
        File(root, ".plain").mkdirs()
        File(root, ".plain/staged.opb").writeText("staged")

        val index = CorpusIndex.of("fixture", root)

        assertEquals(listOf("README", "nested/model.opb.zst"), index.files.map { it.path })
        assertEquals(5L, index.entry("nested/model.opb.zst")?.bytes)
        assertEquals(index, CorpusIndex.decode(CorpusIndex.encode(index)))
    }

    @ParameterizedTest
    @ValueSource(strings = ["../escape", "/escape", "a//b", "a/./b", "a\\b"])
    fun `an index cannot name a path outside its collection`(path: String) {
        assertFailsWith<IllegalArgumentException> {
            CorpusIndex("fixture", listOf(CorpusIndex.Entry(path, "a".repeat(64), 1)))
        }
    }

    @Test
    fun `a listing view has every indexed path and no content`(@TempDir root: File) {
        val index = CorpusIndex(
            "fixture",
            listOf(
                CorpusIndex.Entry("deep/a.cnf.zst", "a".repeat(64), 9),
                CorpusIndex.Entry("b.cnf", "b".repeat(64), 3),
            ),
        )
        val view = CorpusIndexes(root).view(index)

        assertEquals(view.root, CorpusIndexes(root).view(index).root)
        assertEquals(index.files[0], view.entry(File(view.root, "deep/a.cnf.zst")))
        assertEquals(
            listOf("b.cnf", "deep/a.cnf.zst"),
            view.root.walkTopDown().filter { it.isFile }.map { it.relativeTo(view.root).invariantSeparatorsPath }
                .sorted().toList(),
        )
        assertEquals(0L, File(view.root, "b.cnf").length())
        assertEquals(null, CorpusIndexes(root).local("fixture"))
        CorpusIndexes(root).save(index)
        assertEquals(index, CorpusIndexes(root).local("fixture"))
    }

    @Test
    fun `concurrent planners share a complete listing view`(@TempDir root: File) {
        val workers = Executors.newFixedThreadPool(4)
        try {
            val index = CorpusIndex(
                "fixture",
                List(32) { CorpusIndex.Entry("nested/$it.cnf", "a".repeat(64), 9) },
            )
            val ready = CyclicBarrier(4)
            val views = List(4) {
                workers.submit<IndexedCollection> {
                    ready.await(1, TimeUnit.SECONDS)
                    CorpusIndexes(root).view(index)
                }
            }.map { it.get(1, TimeUnit.SECONDS) }

            assertEquals(1, views.map { it.root }.distinct().size)
            for (view in views) {
                assertEquals(
                    index.files.map { it.path }.sorted(),
                    view.root.walkTopDown().filter { it.isFile }
                        .map { it.relativeTo(view.root).invariantSeparatorsPath }.sorted().toList(),
                )
                assertEquals(0L, view.root.walkTopDown().filter { it.isFile }.sumOf { it.length() })
            }
        } finally {
            workers.shutdownNow()
            workers.awaitTermination(1, TimeUnit.SECONDS)
        }
    }

    @Test
    fun `a file cannot replace a listing directory`(@TempDir root: File) {
        val index = CorpusIndex("fixture", listOf(CorpusIndex.Entry("a.cnf", "a".repeat(64), 9)))
        val view = CorpusIndexes(root).view(index)
        view.root.deleteRecursively()
        view.root.writeText("occupied")

        assertFailsWith<FileSystemException> { CorpusIndexes(root).view(index) }
        assertEquals("occupied", view.root.readText())
    }

    @Test
    fun `committed indexes record transitive local MiniZinc includes and survive round trip`(@TempDir root: File) {
        val tree = File(root, "fixture").apply { mkdirs() }
        val workspace = File(root, "workspace")
        File(tree, "dir/model.mzn").apply { parentFile.mkdirs() }.writeText(
            """
            include "globals.mzn";
            include "helper.mzn";
            include "../lib/shared.dzn";
            solve satisfy;
            """.trimIndent(),
        )
        File(tree, "dir/helper.mzn").writeText(
            """
            include "nested.dzn";
            include "model.mzn";
            """.trimIndent(),
        )
        File(tree, "dir/nested.dzn").writeText("int: a = 1;\n")
        File(tree, "dir/plain.mzn").writeText(
            """
            include "globals.mzn";
            solve satisfy;
            """.trimIndent(),
        )
        File(tree, "lib/shared.dzn").apply { parentFile.mkdirs() }.writeText("int: b = 2;\n")

        val generated = CommittedCorpusIndexes.fromSources("fixture", tree)
        CommittedCorpusIndexes.write(generated, workspace)
        val loaded = requireNotNull(CommittedCorpusIndexes.load("fixture", workspace))

        assertEquals(generated.files.sortedBy { it.path }, loaded.files)
        assertEquals(
            listOf("dir/helper.mzn", "dir/nested.dzn", "lib/shared.dzn"),
            loaded.entry("dir/model.mzn")?.includes,
        )
        assertEquals(emptyList(), loaded.entry("dir/plain.mzn")?.includes)
        assertEquals(null, loaded.entry("lib/shared.dzn")?.includes)
        assertEquals(loaded, CorpusIndex.decode(CorpusIndex.encode(loaded)))
    }

    @Test
    fun `corpus index rejects missing duplicate or self MiniZinc include dependencies`() {
        val sha = "a".repeat(64)
        val helper = CorpusIndex.Entry("helper.mzn", sha, 1, includes = emptyList())
        assertFailsWith<IllegalArgumentException> {
            CorpusIndex("fixture", listOf(CorpusIndex.Entry("a.mzn", sha, 1, includes = listOf("missing.mzn"))))
        }
        assertFailsWith<IllegalArgumentException> {
            CorpusIndex("fixture", listOf(CorpusIndex.Entry("a.mzn", sha, 1, includes = listOf("a.mzn"))))
        }
        assertFailsWith<IllegalArgumentException> {
            CorpusIndex(
                "fixture",
                listOf(helper, CorpusIndex.Entry("a.mzn", sha, 1, includes = listOf("helper.mzn", "helper.mzn"))),
            )
        }
    }
}
