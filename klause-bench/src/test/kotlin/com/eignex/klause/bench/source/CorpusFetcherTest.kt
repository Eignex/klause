package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.FetchMethod
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.catalog.RemoteFile
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import org.tukaani.xz.LZMA2Options
import org.tukaani.xz.LZMAOutputStream
import java.io.File
import java.nio.file.Files
import java.util.zip.ZipEntry
import java.util.zip.ZipOutputStream
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse

class CorpusFetcherTest {
    @Test
    fun `declared input discovery includes indexed members absent from a local subset`() {
        val root = Files.createTempDirectory("corpusfetcher").toFile()
        val properties = listOf(
            "klause.bench.corpusCache", "klause.bench.corpus.shared", "klause.bench.declaredInputs",
        ).associateWith(System::getProperty)
        try {
            System.setProperty("klause.bench.corpusCache", root.path)
            System.setProperty("klause.bench.corpus.shared", "false")
            System.setProperty("klause.bench.declaredInputs", "true")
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
        } finally {
            properties.forEach { (name, value) ->
                if (value == null) System.clearProperty(name) else System.setProperty(name, value)
            }
            root.deleteRecursively()
        }
    }

    @Test
    fun `LZMA unpacking preserves original instance bytes`() {
        val root = Files.createTempDirectory("corpusfetcher").toFile()
        try {
            val packed = File(root, "instance.xml.lzma")
            val bytes = "<instance>original source</instance>\n".encodeToByteArray()
            LZMAOutputStream(packed.outputStream(), LZMA2Options(0), bytes.size.toLong()).use { it.write(bytes) }

            CorpusFetcher.unpackLzma(packed)

            assertContentEquals(bytes, File(root, "instance.xml").readBytes())
            assertFalse(packed.exists())
        } finally {
            root.deleteRecursively()
        }
    }

    @Test
    fun `ZIP extraction preserves nested instance bytes`() {
        val root = Files.createTempDirectory("corpusfetcher").toFile()
        try {
            val archive = File(root, "collection.zip")
            val bytes = "<instance>original source</instance>\n".encodeToByteArray()
            ZipOutputStream(archive.outputStream()).use { zip ->
                zip.putNextEntry(ZipEntry("family/instance.xml"))
                zip.write(bytes)
                zip.closeEntry()
            }

            CorpusFetcher.extractZip(archive, File(root, "collection"))

            assertContentEquals(bytes, File(root, "collection/family/instance.xml").readBytes())
        } finally {
            root.deleteRecursively()
        }
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `ZIP extraction rejects entries outside the collection`(absolute: Boolean) {
        val root = Files.createTempDirectory("corpusfetcher").toFile()
        try {
            val archive = File(root, "collection.zip")
            val outside = File(root, "outside.xml")
            val name = if (absolute) outside.absolutePath else "../outside.xml"
            ZipOutputStream(archive.outputStream()).use { zip ->
                zip.putNextEntry(ZipEntry(name))
                zip.write(byteArrayOf(1))
                zip.closeEntry()
            }

            assertFailsWith<IllegalArgumentException> {
                CorpusFetcher.extractZip(archive, File(root, "collection"))
            }

            assertFalse(outside.exists())
        } finally {
            root.deleteRecursively()
        }
    }

    @Test
    fun `HttpFiles exposes selective paths without touching the network`() {
        val collection = ExternalCollection(
            "http-fixture",
            "https://example.invalid/files",
            "test",
            "test",
            FetchMethod.HttpFiles(listOf(RemoteFile("a.mps.bz2", "a.mps"), RemoteFile("b.bz2", "b.mps", emps = true))),
        )

        val selected = CorpusSelection.select(
            collection,
            CorpusSelection.Layout.Flat("", "mps"),
            CorpusSelection.Selection(),
            Category.OPTIMIZATION,
            Format.MPS,
        )

        assertEquals(listOf("a", "b"), selected.map { it.name })
    }

    @Test
    fun `selective HTTP member reuses already unpacked plain file without redownloading`() {
        val root = Files.createTempDirectory("http-reuse").toFile()
        val properties = listOf(
            "klause.bench.corpusCache", "klause.bench.corpus.shared", "klause.bench.declaredInputs",
        ).associateWith(System::getProperty)
        try {
            System.setProperty("klause.bench.corpusCache", root.path)
            System.setProperty("klause.bench.corpus.shared", "false")
            System.setProperty("klause.bench.declaredInputs", "false")
            val dir = File(root, "http-reuse").apply { mkdirs() }
            File(dir, CorpusStore.SELECTIVE).writeText("")
            val unpacked = File(dir, "qap15.mps").apply { writeText("NAME QAP15") }
            val collection = ExternalCollection(
                "http-reuse",
                "https://example.invalid/files",
                "test",
                "test",
                FetchMethod.HttpFiles(listOf(RemoteFile("qap15.mps.bz2", "qap15.mps"))),
            )

            val resolved = CorpusFetcher.resolve(ProblemSource.External(collection, "qap15.mps.zst"))

            assertEquals(unpacked.canonicalFile, resolved.canonicalFile)
        } finally {
            properties.forEach { (name, value) ->
                if (value == null) System.clearProperty(name) else System.setProperty(name, value)
            }
            root.deleteRecursively()
        }
    }
}
