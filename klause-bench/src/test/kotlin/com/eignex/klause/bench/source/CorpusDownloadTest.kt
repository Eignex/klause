package com.eignex.klause.bench.source

import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import java.io.IOException
import java.io.InputStream
import java.net.HttpURLConnection
import java.net.URI
import java.net.URLConnection
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs

class CorpusDownloadTest {
    private val archive = URI("https://corpus.invalid/archive")

    @Test
    fun `a byte range retains the archive identity and requests conditional original bytes`() {
        lateinit var connection: HttpURLConnection
        val identity = CorpusDownload.RangeIdentity(12, "\"archive\"")
        val downloader = CorpusDownload(open = { uri ->
            FakeResponse(uri, 206, rangeHeaders("bytes 4-6/12", identity.etag), length = 3L) {
                byteArrayOf(4, 5, 6).inputStream()
            }.also { connection = it }
        })

        val range = downloader.range(archive, 4, 3, identity)

        assertContentEquals(byteArrayOf(4, 5, 6), range.bytes)
        assertEquals(identity, range.identity)
        assertEquals("bytes=4-6", connection.getRequestProperty("Range"))
        assertEquals("identity", connection.getRequestProperty("Accept-Encoding"))
        assertEquals(identity.etag, connection.getRequestProperty("If-Match"))
    }

    @ParameterizedTest
    @ValueSource(ints = [200, 404, 412])
    fun `a range request never falls back to an unqualified full response`(status: Int) {
        var attempts = 0
        val downloader = CorpusDownload(open = { uri ->
            attempts++
            FakeResponse(uri, status)
        })

        assertFailsWith<CorpusDownload.HttpFailure> { downloader.range(archive, 0, 1) }

        assertEquals(1, attempts)
    }

    @ParameterizedTest
    @ValueSource(strings = ["", "W/\"archive\"", "archive"])
    fun `ranges reject archive identities without a strong ETag`(etag: String) {
        val downloader = CorpusDownload(open = { FakeResponse(it, 206, rangeHeaders("bytes 0-0/12", etag)) })

        assertFailsWith<IllegalArgumentException> { downloader.range(archive, 0, 1) }
    }

    @ParameterizedTest
    @ValueSource(strings = ["bytes 1-1/12", "bytes 0-1/12", "bytes 0-0/*", "bytes 0-0/0"])
    fun `ranges reject coordinates that differ from the requested interval`(contentRange: String) {
        val downloader = CorpusDownload(open = { FakeResponse(it, 206, rangeHeaders(contentRange)) })

        assertFailsWith<IllegalArgumentException> { downloader.range(archive, 0, 1) }
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `a changed archive cannot supply a later range`(sizeChanged: Boolean) {
        val identity = CorpusDownload.RangeIdentity(12, "\"archive\"")
        val headers = if (sizeChanged) {
            rangeHeaders("bytes 0-0/13", identity.etag)
        } else {
            rangeHeaders("bytes 0-0/12", "\"changed\"")
        }
        val downloader = CorpusDownload(open = { FakeResponse(it, 206, headers) })

        assertFailsWith<IllegalArgumentException> { downloader.range(archive, 0, 1, identity) }
    }

    @ParameterizedTest
    @ValueSource(ints = [0, 2])
    fun `ranges reject a body with a different byte count`(size: Int) {
        val downloader = CorpusDownload(open = {
            FakeResponse(it, 206, rangeHeaders("bytes 0-0/12")) { ByteArray(size).inputStream() }
        })

        val failure = assertFailsWith<Exception> { downloader.range(archive, 0, 1) }
        if (size == 0) assertIs<CorpusUnavailable>(failure) else assertIs<IllegalArgumentException>(failure)
    }

    @ParameterizedTest
    @ValueSource(ints = [408, 429, 500, 502, 503, 504])
    fun `exhausted transient HTTP failures signal infrastructure unavailability`(status: Int, @TempDir root: File) {
        var attempts = 0
        val downloader = CorpusDownload(open = { uri ->
            attempts++
            FakeResponse(uri, status)
        }, pause = {})

        assertFailsWith<CorpusUnavailable> { downloader.fetch(archive, File(root, "archive")) }

        assertEquals(CorpusDownload.ATTEMPTS, attempts)
        assertEquals(emptyList(), root.list()!!.toList())
    }

    @Test
    fun `local publication errors are not classified as transient transport failures`(@TempDir root: File) {
        val destination = File(root, "directory").apply { mkdir() }
        var attempts = 0
        val downloader = CorpusDownload(open = { uri ->
            attempts++
            FakeTransfer(uri) { "complete".byteInputStream() }
        }, pause = {})

        val failure = assertFailsWith<IOException> { downloader.fetch(archive, destination) }

        assertFalse(failure is CorpusUnavailable)
        assertEquals(1, attempts)
    }

    @Test
    fun `an interrupted transfer is retried without publishing or appending its partial bytes`(@TempDir root: File) {
        val destination = File(root, "archive")
        destination.writeText("existing")
        var attempts = 0
        val downloader = CorpusDownload(open = { uri ->
            attempts++
            assertEquals("existing", destination.readText())
            object : URLConnection(uri.toURL()) {
                override fun connect() = Unit
                override fun getInputStream(): InputStream = if (attempts == 1) {
                    object : InputStream() {
                        private var bytes = 0
                        override fun read(): Int {
                            if (bytes++ == 0) return 'x'.code
                            throw IOException("connection dropped")
                        }
                    }
                } else {
                    "complete".byteInputStream()
                }
            }
        }, pause = {})

        downloader.fetch(archive, destination)

        assertEquals(2, attempts)
        assertEquals("complete", destination.readText())
        assertEquals(listOf("archive"), root.list()!!.toList())
    }

    @ParameterizedTest
    @ValueSource(ints = [408, 429, 500, 502, 503, 504])
    fun `transient HTTP failures are retried`(status: Int, @TempDir root: File) {
        val destination = File(root, "archive")
        var attempts = 0
        val downloader = CorpusDownload(open = { uri ->
            attempts++
            FakeResponse(uri, if (attempts == 1) status else 200) { "complete".byteInputStream() }
        }, pause = {})

        downloader.fetch(archive, destination)

        assertEquals(2, attempts)
        assertEquals("complete", destination.readText())
    }

    @ParameterizedTest
    @ValueSource(ints = [400, 401, 403, 404, 410])
    fun `permanent HTTP failures do not retry or publish a file`(status: Int, @TempDir root: File) {
        val destination = File(root, "archive")
        var attempts = 0
        val downloader = CorpusDownload(open = { uri ->
            attempts++
            FakeResponse(uri, status)
        }, pause = {})

        assertFailsWith<CorpusDownload.HttpFailure> { downloader.fetch(archive, destination) }

        assertEquals(1, attempts)
        assertFalse(destination.exists())
        assertEquals(emptyList(), root.list()!!.toList())
    }

    @Test
    fun `repeated truncated transfers exhaust bounded retries without publishing incomplete data`(@TempDir root: File) {
        var attempts = 0
        val destination = File(root, "archive")
        val downloader = CorpusDownload(open = { uri ->
            attempts++
            FakeTransfer(uri, length = 100L) { "short".byteInputStream() }
        }, pause = {})

        assertFailsWith<CorpusUnavailable> { downloader.fetch(archive, destination) }

        assertEquals(CorpusDownload.ATTEMPTS, attempts)
        assertFalse(destination.exists())
        assertEquals(emptyList(), root.list()!!.toList())
    }

    @Test
    fun `transient failures back off exponentially up to the cap and honor bounded Retry-After`(@TempDir root: File) {
        val pauses = mutableListOf<Long>()
        val downloader = CorpusDownload(open = { FakeResponse(it, 503) }, pause = { pauses += it })

        assertFailsWith<CorpusUnavailable> { downloader.fetch(archive, File(root, "archive")) }
        assertEquals(listOf(1_000L, 2_000L, 4_000L, 8_000L, 16_000L, 30_000L), pauses)

        val headerPauses = mutableListOf<Long>()
        var attempt = 0
        val withRetryAfter = CorpusDownload(open = { uri ->
            val current = attempt++
            val retryAfter = mapOf("Retry-After" to if (current == 0) "5" else "120")
            FakeResponse(uri, if (current < 2) 429 else 200, retryAfter) { "complete".byteInputStream() }
        }, pause = { headerPauses += it })

        val target = File(root, "recovered")
        withRetryAfter.fetch(archive, target)

        assertEquals(listOf(5_000L, 30_000L), headerPauses)
        assertEquals("complete", target.readText())
    }

    private fun rangeHeaders(contentRange: String, etag: String = "\"archive\"") =
        mapOf("Content-Range" to contentRange, "ETag" to etag)

    private class FakeResponse(
        uri: URI,
        private val status: Int,
        private val headers: Map<String, String> = emptyMap(),
        private val length: Long = -1L,
        private val body: () -> InputStream = { error("unexpected response body") },
    ) : HttpURLConnection(uri.toURL()) {
        override fun connect() = Unit
        override fun disconnect() = Unit
        override fun usingProxy() = false
        override fun getResponseCode() = status
        override fun getHeaderField(name: String): String? = headers[name]
        override fun getContentLengthLong() = length
        override fun getInputStream(): InputStream = body()
    }

    private class FakeTransfer(
        uri: URI,
        private val length: Long = -1L,
        private val body: () -> InputStream,
    ) : URLConnection(uri.toURL()) {
        override fun connect() = Unit
        override fun getContentLengthLong() = length
        override fun getInputStream(): InputStream = body()
    }
}
