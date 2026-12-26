package com.eignex.klause.bench.source

import org.junit.jupiter.api.io.TempDir
import org.tukaani.xz.LZMA2Options
import org.tukaani.xz.XZOutputStream
import java.io.ByteArrayOutputStream
import java.io.File
import java.net.URI
import java.util.zip.GZIPOutputStream
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class CorpusZipCollectionTest {
    @Test
    fun `a corrupted selected member fails its archive checksum before publication`(@TempDir root: File) {
        val original = "NAME ORIGINAL\nENDATA\n".encodeToByteArray()
        val name = "source.mps"
        val archive = zipOf(name to original, stored = setOf(name))
        archive[30 + name.length] = 'X'.code.toByte()
        val downloads = rangeDownload(archive)
        assertFailsWith<IllegalArgumentException> {
            CorpusZipCollection(URI("https://corpus.invalid/collection.zip"), "mps", 1024, downloads)
                .fetch("source.mps.zst", root)
        }
        assertEquals(emptyList(), root.list()!!.toList())
    }

    @Test
    fun `cold discovery and selection fetch only eligible selected member bodies`(@TempDir root: File) {
        val original = "NAME NEOS\nROWS\n N OBJECTIVE\nENDATA\n".encodeToByteArray()
        val gzip = ByteArrayOutputStream().also { out ->
            GZIPOutputStream(out).use { it.write(original) }
        }.toByteArray()
        val archive = zipOf(
            "unrelated" to ByteArray(524288), "nested/neos.mps.gz" to gzip, "other.mps" to original,
            "oversized.mps.gz" to ByteArray(2048), stored = setOf("unrelated"),
        )
        var transferred = 0
        val downloads = rangeDownload(archive) { transferred += it }
        val collection = CorpusZipCollection(URI("https://corpus.invalid/collection.zip"), "mps", 1024, downloads)
        assertEquals(listOf("nested/neos.mps.zst", "other.mps.zst"), collection.paths)

        val selected = collection.fetch("nested/neos.mps.zst", root)

        assertContentEquals(original, CorpusFiles.open(selected).use { it.readBytes() })
        val stored = root.walkTopDown().filter { it.isFile }.map { it.relativeTo(root).path }.toList()
        assertEquals(listOf("nested/neos.mps.zst"), stored)
        assertTrue(transferred < archive.size / 2, "unselected archive bodies must remain unfetched")
    }

    @Test
    fun `selective zip respects subDir nullable size cap and alwaysInclude`() {
        val model = """
            Minimize
             x
            End
        """.trimIndent().encodeToByteArray()
        val large = ByteArray(2048) { ' '.code.toByte() }
        val archive = zipOf(
            "qplib/html/lp/QPLIB_0001.lp" to model,
            "qplib/html/lp/QPLIB_LARGE.lp" to large,
            "qplib/html/lp/QPLIB_DROPPED.lp" to large,
            "qplib/html/gms/QPLIB_0001.gms" to model,
            "other/QPLIB_0002.lp" to model,
        )
        val downloads = rangeDownload(archive)

        val uncapped = CorpusZipCollection(
            URI("https://corpus.invalid/qplib.zip"),
            "lp",
            maxFileBytes = null,
            downloads = downloads,
            subDir = "qplib/html/lp",
        )
        assertEquals(
            listOf(
                "qplib/html/lp/QPLIB_0001.lp.zst",
                "qplib/html/lp/QPLIB_LARGE.lp.zst",
                "qplib/html/lp/QPLIB_DROPPED.lp.zst",
            ),
            uncapped.paths,
        )

        val allowlisted = CorpusZipCollection(
            URI("https://corpus.invalid/qplib.zip"),
            "lp",
            maxFileBytes = 1024,
            downloads = downloads,
            subDir = "qplib/html/lp",
            alwaysInclude = setOf("qplib/html/lp/QPLIB_LARGE.lp"),
        )
        assertEquals(
            listOf("qplib/html/lp/QPLIB_0001.lp.zst", "qplib/html/lp/QPLIB_LARGE.lp.zst"),
            allowlisted.paths,
        )
    }

    @Test
    fun `selective zip fetches plain indexed member paths as stored archives`(@TempDir root: File) {
        val original = """
            Minimize
             x
            End
        """.trimIndent().encodeToByteArray()
        val archive = zipOf("qplib/html/lp/QPLIB_0001.lp" to original)
        val collection = CorpusZipCollection(
            URI("https://corpus.invalid/qplib.zip"),
            "lp",
            maxFileBytes = null,
            downloads = rangeDownload(archive),
            subDir = "qplib/html/lp",
        )

        val fetched = collection.fetch("qplib/html/lp/QPLIB_0001.lp", root)

        assertEquals("qplib/html/lp/QPLIB_0001.lp.zst", fetched.relativeTo(root).invariantSeparatorsPath)
        assertContentEquals(original, CorpusFiles.open(fetched).use { it.readBytes() })
    }

    @Test
    fun `selective zip fetches xz-compressed members without fetching unrelated entries`(@TempDir root: File) {
        val original = "h 1 2 0\n1 -2 0\n".encodeToByteArray()
        val xz = ByteArrayOutputStream().also { out ->
            XZOutputStream(out, LZMA2Options(1)).use { it.write(original) }
        }.toByteArray()
        val archive = zipOf(
            "unrelated.wcnf.xz" to ByteArray(524288),
            "instance.wcnf.xz" to xz,
            stored = setOf("unrelated.wcnf.xz"),
        )
        var transferred = 0
        val collection = CorpusZipCollection(
            URI("https://corpus.invalid/mse24.zip"),
            "wcnf",
            maxFileBytes = null,
            downloads = rangeDownload(archive) { transferred += it },
        )
        assertEquals(listOf("unrelated.wcnf.zst", "instance.wcnf.zst"), collection.paths)

        val fetched = collection.fetch("instance.wcnf", root)

        assertEquals("instance.wcnf.zst", fetched.relativeTo(root).invariantSeparatorsPath)
        assertContentEquals(original, CorpusFiles.open(fetched).use { it.readBytes() })
        assertTrue(transferred < archive.size / 2, "unrelated archive bodies must remain unfetched")
    }
}
