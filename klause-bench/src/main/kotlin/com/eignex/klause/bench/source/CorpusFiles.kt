package com.eignex.klause.bench.source

import com.eignex.klause.bench.lab.LabInputs
import com.eignex.klause.bench.profile.SourcePreparationCapture
import com.github.luben.zstd.ZstdInputStreamNoFinalizer
import com.github.luben.zstd.ZstdOutputStreamNoFinalizer
import java.io.File
import java.io.InputStream
import java.io.InterruptedIOException
import java.nio.channels.FileChannel
import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.StandardCopyOption
import java.nio.file.StandardOpenOption
import java.util.concurrent.ConcurrentHashMap

internal object CorpusFiles {

    const val SUFFIX = ".zst"

    // MiniZinc sources are absent on purpose: `minizinc` reads them as real files and resolves includes beside them.
    val COMPRESSIBLE = setOf("cnf", "wcnf", "opb", "wbo", "xml", "smt2", "mps", "lp", "nl")

    // zstd decodes at the same speed at every level, so the level only trades one-off compression time for size.
    private const val LEVEL = 12

    private const val PARTIAL_SUFFIX = "$SUFFIX.part"

    private const val PROGRESS_EVERY = 1000

    private const val MAX_STAGING_BUFFER_BYTES = 1 shl 16

    // Outside every collection directory, so discovery never walks into it.
    val stagingRoot: File get() = File(CorpusFetcher.cacheRoot, ".plain")

    // Readers of `target` never see a torn file.
    fun replace(target: File, prefix: String, suffix: String = ".tmp", write: (Path) -> Unit) {
        target.parentFile.mkdirs()
        val pending = Files.createTempFile(target.parentFile.toPath(), prefix, suffix)
        try {
            write(pending)
            Files.move(pending, target.toPath(), StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
        } finally {
            Files.deleteIfExists(pending)
        }
    }

    private val locks = ConcurrentHashMap<String, Any>()

    // A file lock excludes other processes only, so threads of this one queue on the path first.
    fun <T> locked(file: File, action: () -> T): T {
        file.parentFile.mkdirs()
        val lock = file.canonicalFile
        return synchronized(locks.computeIfAbsent(lock.path) { Any() }) {
            FileChannel.open(lock.toPath(), StandardOpenOption.CREATE, StandardOpenOption.WRITE).use { channel ->
                channel.lock().use { action() }
            }
        }
    }

    fun isCompressed(file: File): Boolean = file.name.endsWith(SUFFIX)

    fun plainPath(path: String): String = path.removeSuffix(SUFFIX)

    // A tree that still holds a plain copy beside its `.zst` plans exactly like one holding only the stored form,
    // independent of directory listing order.
    val storedFirst: Comparator<String> = compareBy<String> { plainPath(it) }.thenBy { !it.endsWith(SUFFIX) }

    fun formatExtension(file: File): String = plainPath(file.name).substringAfterLast('.', "")

    fun open(file: File): InputStream = if (isCompressed(file)) decompress(file) else file.inputStream()

    fun readText(file: File): String = open(file).bufferedReader().use { it.readText() }

    // For consumers that need a real path; a compressed file is staged under its plain name and deleted afterwards.
    fun <T> withPlainFile(
        file: File,
        checkActive: () -> Unit = {},
        onCleanup: (Long) -> Unit = {},
        stagingDirectory: File = stagingRoot,
        bufferBytes: Int = DEFAULT_BUFFER_SIZE,
        nanoTime: () -> Long = System::nanoTime,
        onCleanupStart: (() -> Unit)? = null,
        block: (File) -> T,
    ): T {
        require(bufferBytes in 1..MAX_STAGING_BUFFER_BYTES)
        fun checkStaging() {
            if (Thread.currentThread().isInterrupted) throw InterruptedIOException("Source staging interrupted")
            checkActive()
        }
        checkStaging()
        if (!isCompressed(file)) return block(file)
        stagingDirectory.mkdirs()
        checkStaging()
        val directory = StagedDirectory(Files.createTempDirectory(stagingDirectory.toPath(), "plain-").toFile(),
            nanoTime, onCleanup, onCleanupStart)
        directory.use {
            checkStaging()
            val plain = File(it.file, plainPath(file.name))
            open(file).use { input ->
                plain.outputStream().use { output ->
                    val buffer = ByteArray(bufferBytes)
                    while (true) {
                        checkStaging()
                        val count = input.read(buffer)
                        checkStaging()
                        if (count < 0) break
                        output.write(buffer, 0, count)
                    }
                }
            }
            checkStaging()
            return block(plain)
        }
    }

    private class StagedDirectory(
        val file: File,
        val nanoTime: () -> Long,
        val onCleanup: (Long) -> Unit,
        val onCleanupStart: (() -> Unit)?,
    ) : AutoCloseable {
        override fun close() {
            val cleanupStart = nanoTime()
            try {
                runCatching { onCleanupStart?.invoke() }
                SourcePreparationCapture.measure("source-cleanup") {
                    check(file.deleteRecursively()) { "Cannot remove staged source: $file" }
                }
            } finally {
                onCleanup(nanoTime() - cleanupStart)
            }
        }
    }

    fun unpack(
        file: File,
        keepPacked: Boolean =
            (System.getenv("LAB_CORPUS_KEEP_PACKED") ?: System.getenv("KLAUSE_BENCH_CORPUS_KEEP_PACKED")) == "true",
    ): File {
        if (!isCompressed(file)) return file
        val plain = File(plainPath(file.path))
        if (keepPacked && plain.isFile) return plain
        withPlainFile(file) { staged ->
            Files.move(staged.toPath(), plain.toPath(), StandardCopyOption.REPLACE_EXISTING)
        }
        if (!keepPacked) check(file.delete()) { "cannot remove unpacked instance: $file" }
        return plain
    }

    // The archive is renamed into place only once its decompressed bytes hash equal to the original, and the original
    // is deleted only after that, so an interruption at any point loses nothing.
    fun compress(plain: File): File {
        val packed = File(plain.path + SUFFIX)
        val partial = File(plain.path + PARTIAL_SUFFIX)
        plain.inputStream().use { input ->
            ZstdOutputStreamNoFinalizer(partial.outputStream(), LEVEL).setChecksum(true).use { input.copyTo(it) }
        }
        val expected = open(plain).use { it.sha256Digest().hash }
        val actual = decompress(partial).use { it.sha256Digest().hash }
        if (!expected.contentEquals(actual)) {
            partial.delete()
            error("zstd round trip of $plain does not reproduce its bytes")
        }
        Files.move(partial.toPath(), packed.toPath(), StandardCopyOption.REPLACE_EXISTING)
        plain.delete()
        return packed
    }

    data class Compressed(val files: Int, val plainBytes: Long, val packedBytes: Long)

    // Idempotent: a partial archive left by an interrupted pass is discarded and redone. Git checkouts are skipped
    // whole, since they hold MiniZinc corpora that `minizinc` and git read as real files.
    fun compressTree(root: File, log: (String) -> Unit = {}): Compressed {
        val staging = stagingRoot.absoluteFile
        val portable = File(CorpusFetcher.cacheRoot, LabInputs.PORTABLE_CORPUS_DIR).absoluteFile
        val tree = root.walkTopDown()
            .onEnter {
                it.name != ".git" && !File(it, ".git").exists() &&
                    it.absoluteFile != staging && it.absoluteFile != portable
            }
            .filter { it.isFile }
            .toList()
        tree.filter { it.name.endsWith(PARTIAL_SUFFIX) }.forEach { it.delete() }
        val pending = tree.filter { !isCompressed(it) && it.extension in COMPRESSIBLE }
        var plainBytes = 0L
        var packedBytes = 0L
        pending.forEachIndexed { i, file ->
            plainBytes += file.length()
            packedBytes += compress(file).length()
            if ((i + 1) % PROGRESS_EVERY == 0) log("compressed ${i + 1}/${pending.size} instance(s) under $root")
        }
        return Compressed(pending.size, plainBytes, packedBytes)
    }

    private fun decompress(file: File): InputStream = ZstdInputStreamNoFinalizer(file.inputStream())
}
