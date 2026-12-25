package com.eignex.klause.bench.source

import org.junit.jupiter.api.io.TempDir
import java.io.File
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
    fun `addBytesUnder updates recorded size incrementally without rewalking the collection`(@TempDir root: File) {
        collection(root, "col")
        var walks = 0
        val cache = CorpusCache(root, capBytes = null, measureSize = { dir ->
            walks++
            CorpusCache.sizeOf(dir)
        })
        cache.recordSize("col")
        walks = 0
        val first = File(root, "col/fam/extra1.cnf").apply { writeBytes(ByteArray(40)) }
        val second = File(root, "col/fam/extra2.cnf").apply { writeBytes(ByteArray(60)) }

        cache.addBytesUnder(first, 40L)
        cache.addBytesUnder(second, 60L)
        cache.addBytesUnder(second, -25L)
        cache.addBytesUnder(second, 0L)

        assertEquals(0, walks)
        assertEquals(SIZE + 75L, cache.collections().single().bytes)
        assertEquals(0, walks)
    }

    @Test
    fun `addBytesUnder falls back to a single walk when metadata has no recorded bytes`(@TempDir root: File) {
        collection(root, "col")
        var walks = 0
        val cache = CorpusCache(root, capBytes = null, measureSize = { dir ->
            walks++
            CorpusCache.sizeOf(dir)
        })
        val first = File(root, "col/fam/extra1.cnf").apply { writeBytes(ByteArray(50)) }

        cache.addBytesUnder(first, 50L)
        val second = File(root, "col/fam/extra2.cnf").apply { writeBytes(ByteArray(30)) }
        cache.addBytesUnder(second, 30L)

        assertEquals(1, walks)
        assertEquals(SIZE + 80L, cache.collections().single().bytes)
    }

    @Test
    fun `batch defers size updates and cap enforcement to a single flush per collection`(@TempDir root: File) {
        collection(root, "idle")
        collection(root, "tracked")
        collection(root, "untracked")
        CorpusCache(root, capBytes = null, clock = { 1L }).apply {
            markUsed("idle")
            recordSize("idle")
            recordSize("tracked")
        }
        var walks = 0
        val cache = CorpusCache(root, capBytes = 250L, clock = { 2L }, measureSize = { dir ->
            walks++
            CorpusCache.sizeOf(dir)
        })

        CorpusCache.Batch { cache }.use { batch ->
            val trackedFirst = File(root, "tracked/fam/a.cnf").apply { writeBytes(ByteArray(40)) }
            val trackedSecond = File(root, "tracked/fam/b.cnf").apply { writeBytes(ByteArray(60)) }
            val untrackedFirst = File(root, "untracked/fam/a.cnf").apply { writeBytes(ByteArray(30)) }
            val untrackedSecond = File(root, "untracked/fam/b.cnf").apply { writeBytes(ByteArray(20)) }
            batch.markUsedUnder(trackedFirst)
            batch.markUsedUnder(untrackedFirst)
            batch.addBytesUnder(trackedFirst, 40L, enforceCap = true)
            batch.addBytesUnder(trackedSecond, 60L, enforceCap = true)
            batch.addBytesUnder(untrackedFirst, 30L, enforceCap = true)
            batch.addBytesUnder(untrackedSecond, 20L, enforceCap = true)

            assertEquals(0, walks)
            assertTrue(File(root, "idle").isDirectory)
        }

        assertEquals(1, walks)
        assertFalse(File(root, "idle").exists())
        val sizes = cache.collections().associate { it.id to it.bytes }
        assertEquals(mapOf("tracked" to SIZE + 100L, "untracked" to SIZE + 50L), sizes)
    }

    @Test
    fun `concurrent addBytes calls across cache instances preserve every increment`(@TempDir root: File) {
        collection(root, "col")
        CorpusCache(root, capBytes = null).recordSize("col")
        val threads = 4
        val updatesPerThread = 25
        val start = CountDownLatch(1)
        val failure = AtomicReference<Throwable?>()

        val workers = List(threads) {
            Thread {
                start.await()
                val cache = CorpusCache(root, capBytes = null)
                repeat(updatesPerThread) { cache.addBytes("col", 10L) }
            }.apply {
                setUncaughtExceptionHandler { _, error -> failure.compareAndSet(null, error) }
                start()
            }
        }
        start.countDown()
        workers.forEach { it.join() }

        failure.get()?.let { throw it }
        val expected = SIZE + threads * updatesPerThread * 10L
        assertEquals(expected, CorpusCache(root, capBytes = null).collections().single().bytes)
    }

    @Test
    fun `parseCapBytes should read zero and off as no cap`() {
        assertNull(CorpusCache.parseCapBytes("0"))
        assertNull(CorpusCache.parseCapBytes("off"))
    }

    private fun collection(root: File, id: String) {
        File(root, "$id/fam").mkdirs()
        File(root, "$id/fam/inst.cnf").writeBytes(ByteArray(SIZE.toInt()))
    }

    private companion object {
        const val SIZE = 100L
    }
}
