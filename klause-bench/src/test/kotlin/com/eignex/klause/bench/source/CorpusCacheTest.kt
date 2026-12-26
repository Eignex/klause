package com.eignex.klause.bench.source

import org.junit.jupiter.api.io.TempDir
import java.io.File
import java.nio.file.Files
import java.util.concurrent.CountDownLatch
import java.util.concurrent.atomic.AtomicReference
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CorpusCacheTest {

    @Test
    fun `enforce should evict the least recently used collection first`(@TempDir root: File) {
        listOf("old" to 1L, "mid" to 2L, "new" to 3L).forEach { (id, usedAt) ->
            collection(root, id)
            CorpusCache(root, capBytes = null, clock = { usedAt }).markUsed(id)
        }

        val result = CorpusCache(root, capBytes = 2 * SIZE).enforce()

        assertEquals(listOf("old"), result.evicted.map { it.id })
        assertFalse(File(root, "old").exists())
        assertTrue(File(root, "mid").isDirectory && File(root, "new").isDirectory)
    }

    @Test
    fun `enforce should never evict a collection used in the current run`(@TempDir root: File) {
        listOf("pinned" to 1L, "idle" to 2L).forEach { (id, usedAt) ->
            collection(root, id)
            CorpusCache(root, capBytes = null, clock = { usedAt }).markUsed(id)
        }

        val result = CorpusCache(root, capBytes = 1, inUse = mutableSetOf("pinned")).enforce()

        assertEquals(listOf("idle"), result.evicted.map { it.id })
        assertTrue(File(root, "pinned").isDirectory)
        assertEquals(SIZE, result.totalBytes)
    }

    @Test
    fun `enforce should evict nothing while the cache is under its cap`(@TempDir root: File) {
        collection(root, "a")
        collection(root, "b")

        val result = CorpusCache(root, capBytes = 2 * SIZE).enforce()

        assertTrue(result.evicted.isEmpty())
        assertTrue(File(root, "a").isDirectory && File(root, "b").isDirectory)
    }

    @Test
    fun `an interrupted eviction should not count as present and the next enforce should remove it`(
        @TempDir root: File,
    ) {
        File(root, ".trash/gone.1/fam").mkdirs()
        File(root, ".trash/gone.1/fam/inst.cnf").writeText("p cnf 1 1\n1 0\n")
        val cache = CorpusCache(root, capBytes = SIZE)

        assertFalse(cache.isPresent("gone"))
        assertTrue(cache.collections().isEmpty())
        cache.enforce()
        assertTrue(File(root, ".trash").list().orEmpty().isEmpty())
    }

    @Test
    fun `portable staging participates in cache accounting and LRU eviction`(@TempDir root: File) {
        val staged = File(root, ".portable/hash/input-model.opb").apply {
            parentFile.mkdirs()
            writeBytes(ByteArray(SIZE.toInt()))
        }
        collection(root, "recent")
        CorpusCache(root, capBytes = null, clock = { 1L }).apply {
            markUsedUnder(staged)
            recordSizesUnder(staged)
        }
        CorpusCache(root, capBytes = null, clock = { 2L }).markUsed("recent")

        val pinned = CorpusCache(root, capBytes = SIZE, inUse = mutableSetOf(".portable")).enforce()
        assertEquals(listOf("recent"), pinned.evicted.map { it.id })
        assertTrue(staged.isFile)

        collection(root, "newer")
        CorpusCache(root, capBytes = null, clock = { 3L }).markUsed("newer")
        val evicted = CorpusCache(root, capBytes = SIZE).enforce()

        assertEquals(listOf(".portable"), evicted.evicted.map { it.id })
        assertFalse(File(root, ".portable").exists())
        assertTrue(File(root, "newer").isDirectory)
    }

    @Test
    fun `commitFile updates cache accounting incrementally without rewalking the collection`(@TempDir root: File) {
        collection(root, "idle")
        collection(root, "col")
        CorpusCache(root, capBytes = null, clock = { 1L }).apply {
            markUsed("idle")
            recordSize("idle")
            recordSize("col")
        }
        var walks = 0
        val cache = CorpusCache(
            root,
            capBytes = 250L,
            inUse = mutableSetOf("col"),
            clock = { 2L },
            measureSize = { dir ->
                walks++
                CorpusCache.sizeOf(dir)
            },
        )
        val staging = File(root, ".plain").apply { mkdirs() }
        val pending = File(staging, "extra.tmp").apply { writeBytes(ByteArray(60)) }
        val target = File(root, "col/fam/extra.cnf").toPath()

        assertTrue(cache.commitFile(target, pending.toPath(), 60L) { false })
        val result = cache.enforce()

        assertEquals(0, walks)
        assertTrue(target.toFile().isFile)
        assertEquals(listOf("idle"), result.evicted.map { it.id })
    }

    @Test
    fun `commitFile falls back to a single baseline walk when metadata has no recorded bytes`(@TempDir root: File) {
        collection(root, "idle")
        collection(root, "col")
        CorpusCache(root, capBytes = null, clock = { 1L }).apply {
            markUsed("idle")
            recordSize("idle")
        }
        var walks = 0
        val cache = CorpusCache(
            root,
            capBytes = 250L,
            inUse = mutableSetOf("col"),
            clock = { 2L },
            measureSize = { dir ->
                walks++
                CorpusCache.sizeOf(dir)
            },
        )
        val staging = File(root, ".plain").apply { mkdirs() }
        val pendingFirst = File(staging, "first.tmp").apply { writeBytes(ByteArray(30)) }
        val pendingSecond = File(staging, "second.tmp").apply { writeBytes(ByteArray(30)) }

        assertTrue(cache.commitFile(File(root, "col/fam/first.cnf").toPath(), pendingFirst.toPath(), 30L) { false })
        val underCap = cache.enforce()
        assertTrue(cache.commitFile(File(root, "col/fam/second.cnf").toPath(), pendingSecond.toPath(), 30L) { false })
        val overCap = cache.enforce()

        assertEquals(1, walks)
        assertTrue(underCap.evicted.isEmpty())
        assertEquals(listOf("idle"), overCap.evicted.map { it.id })
    }

    @Test
    fun `batch defers cap enforcement until flush`(@TempDir root: File) {
        collection(root, "idle")
        collection(root, "col")
        CorpusCache(root, capBytes = null, clock = { 1L }).apply {
            markUsed("idle")
            recordSize("idle")
            recordSize("col")
        }
        var walks = 0
        val cache = CorpusCache(root, capBytes = 250L, clock = { 2L }, measureSize = { dir ->
            walks++
            CorpusCache.sizeOf(dir)
        })
        val staging = File(root, ".plain").apply { mkdirs() }

        CorpusCache.Batch { cache }.use { batch ->
            batch.markUsedUnder(File(root, "col"))
            for (name in listOf("a.cnf", "b.cnf")) {
                val pending = File(staging, "$name.tmp").apply { writeBytes(ByteArray(40)) }
                val target = File(root, "col/fam/$name").toPath()
                assertTrue(batch.cache().commitFile(target, pending.toPath(), 40L) { false })
                batch.requestEnforce()
            }

            assertEquals(0, walks)
            assertTrue(File(root, "idle").isDirectory)
        }

        assertEquals(0, walks)
        assertFalse(File(root, "idle").exists())
        assertTrue(File(root, "col").isDirectory)
    }

    @Test
    fun `concurrent commitFile calls preserve increments and avoid double counting shared targets`(
        @TempDir root: File,
    ) {
        collection(root, "idle")
        collection(root, "col")
        CorpusCache(root, capBytes = null, clock = { 1L }).apply {
            markUsed("idle")
            recordSize("idle")
        }
        val staging = File(root, ".plain").apply { mkdirs() }
        val threads = 4
        val distinctPerThread = 10
        val distinctSize = 10
        val sharedSize = 50
        val sharedTarget = File(root, "col/fam/shared.cnf").toPath()
        val start = CountDownLatch(1)
        val failure = AtomicReference<Throwable?>()

        val workers = List(threads) { threadId ->
            Thread {
                start.await()
                val cache = CorpusCache(root, capBytes = null)
                val sharedPending = File(staging, "shared-$threadId.tmp").apply { writeBytes(ByteArray(sharedSize)) }
                try {
                    cache.commitFile(sharedTarget, sharedPending.toPath(), sharedSize.toLong()) {
                        Files.isRegularFile(sharedTarget)
                    }
                } finally {
                    sharedPending.delete()
                }
                repeat(distinctPerThread) { index ->
                    val pending = File(staging, "d-$threadId-$index.tmp").apply { writeBytes(ByteArray(distinctSize)) }
                    val target = File(root, "col/fam/d-$threadId-$index.cnf").toPath()
                    cache.commitFile(target, pending.toPath(), distinctSize.toLong()) { false }
                }
            }.apply {
                setUncaughtExceptionHandler { _, error -> failure.compareAndSet(null, error) }
                start()
            }
        }
        start.countDown()
        workers.forEach { it.join() }

        failure.get()?.let { throw it }
        val expectedTotal = SIZE + SIZE + threads * distinctPerThread * distinctSize + sharedSize
        val atCap = CorpusCache(root, capBytes = expectedTotal, inUse = mutableSetOf("col")).enforce()
        val belowCap = CorpusCache(root, capBytes = expectedTotal - 1L, inUse = mutableSetOf("col")).enforce()
        assertTrue(atCap.evicted.isEmpty())
        assertEquals(listOf("idle"), belowCap.evicted.map { it.id })
    }

    @Test
    fun `parseCapBytes should read zero and off as no cap`() {
        assertNull(CorpusCache.parseCapBytes("0"))
        assertNull(CorpusCache.parseCapBytes("off"))
    }

    @Test
    fun `configuredCapBytes falls back from property to klause env to lab env`() {
        assertEquals(4_000_000_000L, CorpusCache.configuredCapBytes(property = "4") { "12" })
        assertEquals(
            8_000_000_000L,
            CorpusCache.configuredCapBytes(property = null) { key ->
                mapOf("KLAUSE_BENCH_CORPUS_MAX_GB" to "8", "LAB_CORPUS_MAX_GB" to "16")[key]
            },
        )
        assertEquals(
            16_000_000_000L,
            CorpusCache.configuredCapBytes(property = null) { key ->
                mapOf("LAB_CORPUS_MAX_GB" to "16")[key]
            },
        )
    }

    private fun collection(root: File, id: String) {
        File(root, "$id/fam").mkdirs()
        File(root, "$id/fam/inst.cnf").writeBytes(ByteArray(SIZE.toInt()))
    }

    private companion object {
        const val SIZE = 100L
    }
}
