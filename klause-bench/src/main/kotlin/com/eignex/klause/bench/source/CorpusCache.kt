package com.eignex.klause.bench.source

import com.eignex.klause.bench.lab.LabInputs
import java.io.File
import java.io.IOException
import java.nio.channels.FileChannel
import java.nio.file.Files
import java.nio.file.StandardCopyOption
import java.nio.file.StandardOpenOption
import java.util.Properties
import java.util.concurrent.ConcurrentHashMap

// Size and last-use metadata live in `.meta/<id>.properties`, avoiding instance-file walks. Collections in inUse are
// pinned for the run; evicted collections can be fetched again.
internal class CorpusCache(
    private val root: File,
    private val capBytes: Long?,
    private val inUse: MutableSet<String> = HashSet(),
    private val clock: () -> Long = System::currentTimeMillis,
    private val log: (String) -> Unit = {},
    private val measureSize: (File) -> Long = Companion::sizeOf,
) {

    data class Entry(val id: String, val bytes: Long, val lastUsedMillis: Long, val inUse: Boolean)

    data class Eviction(val evicted: List<Entry>, val totalBytes: Long)

    // Batches per-file cache accounting across a plan so each modified collection writes metadata and enforces once.
    internal class Batch(private val cacheProvider: () -> CorpusCache) : AutoCloseable {
        private var resolvedCache: CorpusCache? = null
        private val marked = HashSet<String>()
        private val recount = LinkedHashSet<String>()
        private val deltas = LinkedHashMap<String, Long>()
        private var enforce = false

        private fun cache(): CorpusCache = resolvedCache ?: cacheProvider().also { resolvedCache = it }

        fun markUsedUnder(file: File) {
            val id = cache().managedId(file) ?: return
            if (marked.add(id)) cache().markUsed(id)
        }

        fun addBytesUnder(file: File, deltaBytes: Long, enforceCap: Boolean = false) {
            if (enforceCap) enforce = true
            if (deltaBytes == 0L) return
            val active = cache()
            val id = active.managedId(file) ?: return
            if (id in recount) return
            val existing = deltas[id]
            if (existing != null) {
                deltas[id] = existing + deltaBytes
            } else if (active.hasRecordedSize(id)) {
                deltas[id] = deltaBytes
            } else {
                recount.add(id)
            }
        }

        fun flush() {
            if (recount.isEmpty() && deltas.isEmpty() && !enforce) return
            val active = cache()
            val pendingRecount = recount.toList()
            val pendingDeltas = deltas.toMap()
            val shouldEnforce = enforce
            recount.clear()
            deltas.clear()
            enforce = false
            for (id in pendingRecount) {
                active.recordSize(id)
            }
            for ((id, delta) in pendingDeltas) {
                active.addBytes(id, delta)
            }
            if (shouldEnforce) active.enforce()
        }

        override fun close() {
            flush()
        }
    }

    private val metaDir: File get() = File(root, META_DIR)

    private val trashDir: File get() = File(root, TRASH_DIR)

    // An eviction moves the directory out in one rename, so a collection is whole or absent, never half-deleted.
    fun isPresent(id: String): Boolean = File(root, id).let { it.isDirectory && it.list()?.isNotEmpty() == true }

    fun markUsed(id: String) {
        val first = synchronized(inUse) { inUse.add(id) }
        if (first) {
            withMetaLock(id) { writeMeta(id, readMeta(id).apply { setProperty(LAST_USED, clock().toString()) }) }
        }
    }

    fun markUsedUnder(dir: File) {
        managedTop(dir)?.let { markUsed(it.name) }
    }

    fun recordSize(id: String) {
        withMetaLock(id) {
            writeMeta(id, readMeta(id).apply { setProperty(BYTES, measureSize(File(root, id)).toString()) })
        }
    }

    fun recordSizesUnder(dir: File) {
        if (dir.canonicalFile == root.canonicalFile) {
            collectionDirs().forEach { recordSize(it.name) }
            return
        }
        managedTop(dir)?.let { recordSize(it.name) }
    }

    fun addBytes(id: String, deltaBytes: Long) {
        if (deltaBytes == 0L) return
        withMetaLock(id) {
            val meta = readMeta(id)
            val recorded = meta.getProperty(BYTES)?.toLongOrNull()?.takeIf { it >= 0L }
            val updated = if (recorded != null) {
                (recorded + deltaBytes).coerceAtLeast(0L)
            } else {
                measureSize(File(root, id))
            }
            writeMeta(id, meta.apply { setProperty(BYTES, updated.toString()) })
        }
    }

    fun addBytesUnder(file: File, deltaBytes: Long) {
        if (deltaBytes == 0L) return
        managedTop(file)?.let { addBytes(it.name, deltaBytes) }
    }

    internal fun managedId(file: File): String? = managedTop(file)?.name

    internal fun hasRecordedSize(id: String): Boolean =
        readMeta(id).getProperty(BYTES)?.toLongOrNull()?.let { it >= 0L } == true

    fun collections(): List<Entry> {
        val pinned = synchronized(inUse) { inUse.toSet() }
        return collectionDirs().map { entry(it, pinned) }.sortedWith(compareBy({ it.lastUsedMillis }, { it.id }))
    }

    // When only in-use collections remain the pass warns and stops over the cap rather than failing the run.
    fun enforce(): Eviction {
        sweep()
        val entries = collections()
        var total = entries.sumOf { it.bytes }
        val cap = capBytes ?: return Eviction(emptyList(), total)
        val evicted = ArrayList<Entry>()
        for (victim in entries) {
            if (total <= cap) break
            if (victim.inUse) continue
            evict(victim.id)
            evicted += victim
            total -= victim.bytes
            log("evicted '${victim.id}' (${victim.bytes / MIB} MiB) to stay under the ${cap / MIB} MiB corpus cap")
        }
        if (total > cap) log("corpus cache holds ${total / MIB} MiB, over its ${cap / MIB} MiB cap, all in use")
        return Eviction(evicted, total)
    }

    private fun collectionDirs(): List<File> =
        root.listFiles(::managedDir).orEmpty().toList()

    private fun managedDir(file: File): Boolean =
        file.isDirectory && (!file.name.startsWith(".") || file.name == LabInputs.PORTABLE_CORPUS_DIR)

    private fun managedTop(dir: File): File? {
        val top = root.canonicalFile
        val target = dir.canonicalFile
        if (target == top) return null
        var cur: File? = target
        while (cur != null && cur.parentFile != top) cur = cur.parentFile
        return cur?.takeIf(::managedDir)
    }

    private fun entry(dir: File, pinned: Set<String>): Entry {
        val meta = readMeta(dir.name)
        val bytes = meta.getProperty(BYTES)?.toLongOrNull()?.takeIf { it >= 0L } ?: withMetaLock(dir.name) {
            val lockedMeta = readMeta(dir.name)
            lockedMeta.getProperty(BYTES)?.toLongOrNull()?.takeIf { it >= 0L } ?: measureSize(dir).also {
                writeMeta(dir.name, lockedMeta.apply { setProperty(BYTES, it.toString()) })
            }
        }
        val lastUsed = meta.getProperty(LAST_USED)?.toLongOrNull() ?: dir.lastModified()
        return Entry(dir.name, bytes, lastUsed, dir.name in pinned)
    }

    // Renamed into the trash first, so an interrupted delete leaves nothing that reads as fetched; sweep finishes it.
    private fun evict(id: String) {
        trashDir.mkdirs()
        val trashed = File(trashDir, "$id.${System.nanoTime()}")
        Files.move(File(root, id).toPath(), trashed.toPath(), StandardCopyOption.ATOMIC_MOVE)
        withMetaLock(id) { metaFile(id).delete() }
        trashed.deleteRecursively()
    }

    private fun sweep() {
        trashDir.listFiles().orEmpty().forEach { it.deleteRecursively() }
        val pinned = synchronized(inUse) { inUse.toSet() }
        metaDir.listFiles { f -> f.name.endsWith(META_SUFFIX) }.orEmpty()
            .filter { meta ->
                val id = meta.name.removeSuffix(META_SUFFIX)
                id !in pinned && !File(root, id).isDirectory
            }
            .forEach { it.delete() }
    }

    private fun metaFile(id: String) = File(metaDir, id + META_SUFFIX)

    private fun readMeta(id: String): Properties {
        val props = Properties()
        val file = metaFile(id)
        if (file.isFile) {
            try {
                file.inputStream().use { props.load(it) }
            } catch (_: IOException) {
                props.clear()
            }
        }
        return props
    }

    // Serializes metadata read-modify-write across threads and processes so concurrent increments cannot overwrite.
    private fun <T> withMetaLock(id: String, action: () -> T): T {
        metaDir.mkdirs()
        val lock = File(metaDir, "$id$META_LOCK_SUFFIX").canonicalFile
        return synchronized(metaLocks.computeIfAbsent(lock.path) { Any() }) {
            FileChannel.open(lock.toPath(), StandardOpenOption.CREATE, StandardOpenOption.WRITE).use { channel ->
                channel.lock().use { action() }
            }
        }
    }

    // Temp file and rename, so a reader never sees a torn file.
    private fun writeMeta(id: String, props: Properties) {
        metaDir.mkdirs()
        val tmp = Files.createTempFile(metaDir.toPath(), "$id.", ".tmp").toFile()
        tmp.outputStream().use { props.store(it, null) }
        Files.move(tmp.toPath(), metaFile(id).toPath(), StandardCopyOption.REPLACE_EXISTING)
    }

    companion object {
        // Leaves a small disk room for one large collection fetched on top.
        const val DEFAULT_MAX_GB = 60.0

        private const val GB = 1_000_000_000.0

        private const val MIB = 1024L * 1024

        private const val META_DIR = ".meta"

        private const val TRASH_DIR = ".trash"

        private const val META_SUFFIX = ".properties"

        private const val META_LOCK_SUFFIX = ".lock"

        private const val BYTES = "bytes"

        private const val LAST_USED = "lastUsed"

        private val metaLocks = ConcurrentHashMap<String, Any>()

        internal fun sizeOf(dir: File): Long = dir.walkTopDown().filter { it.isFile }.sumOf { it.length() }

        fun configuredCapBytes(): Long? {
            val raw = System.getProperty("klause.bench.corpus.maxGb")
                ?: System.getenv("KLAUSE_BENCH_CORPUS_MAX_GB")?.takeIf { it.isNotBlank() }
            return parseCapBytes(raw)
        }

        // Null (no cap) for `0` or `off`.
        fun parseCapBytes(raw: String?): Long? {
            val value = raw?.trim() ?: return (DEFAULT_MAX_GB * GB).toLong()
            if (value.equals("off", ignoreCase = true)) return null
            val gb = requireNotNull(value.toDoubleOrNull()) { "corpus cache cap '$value' is not a number of GB" }
            require(gb >= 0) { "corpus cache cap '$value' is negative" }
            return if (gb == 0.0) null else (gb * GB).toLong()
        }
    }
}
