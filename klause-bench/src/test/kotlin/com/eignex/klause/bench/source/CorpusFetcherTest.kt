package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.FetchMethod
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.catalog.corpus
import com.eignex.klause.bench.withSystemProperties
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.NullSource
import org.junit.jupiter.params.provider.ValueSource
import org.tukaani.xz.LZMA2Options
import org.tukaani.xz.LZMAOutputStream
import java.io.File
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse

class CorpusFetcherTest {
    @ParameterizedTest
    @NullSource
    @ValueSource(strings = ["false", "true"])
    fun `indexed discovery includes members absent from a local subset`(declared: String?, @TempDir root: File) {
        withSystemProperties(
            "klause.bench.corpusCache" to root.path,
            "klause.bench.corpus.shared" to "false",
            "klause.bench.declaredInputs" to declared,
        ) {
            val pack = File(root, "pack").apply { mkdirs() }
            File(pack, "present.mps").writeText("present source")
            File(pack, "missing.mps").writeText("missing source")
            CorpusIndexes(root).save(CorpusIndex.of("fixture", pack))
            val subset = File(root, "fixture").apply { mkdirs() }
            File(pack, "present.mps").copyTo(File(subset, "present.mps"))
            val collection = ExternalCollection(
                "fixture", "https://example.invalid/fixture.zip", "test", "test", FetchMethod.Zip,
            )

            val selected = CorpusSelection.select(
                collection, CorpusSelection.Layout.Flat("", "mps"), CorpusSelection.Selection(),
                Category.OPTIMIZATION, Format.MPS,
            )

            assertEquals(setOf("missing", "present"), selected.map { it.name }.toSet())
        }
    }

    @Test
    fun `LZMA unpacking preserves original instance bytes`(@TempDir root: File) {
        val packed = File(root, "instance.xml.lzma")
        val bytes = "<instance>original source</instance>\n".encodeToByteArray()
        LZMAOutputStream(packed.outputStream(), LZMA2Options(0), bytes.size.toLong()).use { it.write(bytes) }

        CorpusFetcher.unpackLzma(packed)

        assertContentEquals(bytes, File(root, "instance.xml").readBytes())
        assertFalse(packed.exists())
    }

    @Test
    fun `ZIP extraction preserves nested instance bytes`(@TempDir root: File) {
        val archive = File(root, "collection.zip")
        val bytes = "<instance>original source</instance>\n".encodeToByteArray()
        archive.writeBytes(zipOf("family/instance.xml" to bytes))

        CorpusFetcher.extractZip(archive, File(root, "collection"))

        assertContentEquals(bytes, File(root, "collection/family/instance.xml").readBytes())
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `ZIP extraction rejects entries outside the collection`(absolute: Boolean, @TempDir root: File) {
        val archive = File(root, "collection.zip")
        val outside = File(root, "outside.xml")
        val name = if (absolute) outside.absolutePath else "../outside.xml"
        archive.writeBytes(zipOf(name to byteArrayOf(1)))

        assertFailsWith<IllegalArgumentException> {
            CorpusFetcher.extractZip(archive, File(root, "collection"))
        }

        assertFalse(outside.exists())
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `indexed HTTP member resolves from a plain cache entry or its upstream path`(
        cached: Boolean,
        @TempDir root: File,
    ) {
        withSystemProperties(
            "klause.bench.corpusCache" to root.path,
            "klause.bench.corpus.shared" to "false",
            "klause.bench.declaredInputs" to "false",
        ) {
            val model = CorpusFetcher.resolve(corpus("mps/feasible-tiny.mps"))
            val upstream = File(root, "origin").apply { mkdirs() }
            val dir = if (cached) File(root, "http-reuse") else File(upstream, "models")
            model.copyTo(File(dir, model.name))
            CorpusIndexes(root).save(CorpusIndex.of("http-reuse", dir))
            if (cached) File(dir, CorpusStore.SELECTIVE).writeText("")
            val collection = ExternalCollection(
                "http-reuse", upstream.toURI().toString(), "test", "test", FetchMethod.HttpMps { "models/$it.mps" },
            )

            val resolved = CorpusFetcher.resolve(ProblemSource.External(collection, "${model.name}.zst"))

            assertEquals(model.readText(), CorpusFiles.readText(resolved))
        }
    }

    @ParameterizedTest
    @ValueSource(strings = ["qplib/html/lp/QPLIB_0001.lp", "qplib/html/lp/QPLIB_0001.lp.zst"])
    fun `selective ZIP member resolves plain and compressed paths from local cache without network`(
        relPath: String,
        @TempDir root: File,
    ) {
        withSystemProperties(
            "klause.bench.corpusCache" to root.path,
            "klause.bench.corpus.shared" to "false",
            "klause.bench.declaredInputs" to "false",
        ) {
            val dir = File(root, "zip-reuse").apply { mkdirs() }
            File(dir, CorpusStore.SELECTIVE).writeText("")
            val cached = File(dir, "qplib/html/lp/QPLIB_0001.lp.zst").apply {
                parentFile.mkdirs()
                writeBytes(byteArrayOf(1, 2, 3))
            }
            val collection = ExternalCollection(
                "zip-reuse",
                "https://example.invalid/qplib.zip",
                "test",
                "test",
                FetchMethod.SelectiveZip("lp", subDir = "qplib/html/lp"),
            )

            val resolved = CorpusFetcher.resolve(ProblemSource.External(collection, relPath))

            assertEquals(cached.canonicalFile, resolved.canonicalFile)
        }
    }
}
