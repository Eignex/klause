@file:OptIn(kotlinx.cinterop.ExperimentalForeignApi::class)

package com.eignex.util.io

import kotlinx.cinterop.CPointer
import kotlinx.cinterop.addressOf
import kotlinx.cinterop.alloc
import kotlinx.cinterop.memScoped
import kotlinx.cinterop.ptr
import kotlinx.cinterop.usePinned
import platform.posix.FILE
import platform.posix.S_IFMT
import platform.posix.S_IFREG
import platform.posix.fclose
import platform.posix.ferror
import platform.posix.fopen
import platform.posix.fread
import platform.posix.pclose
import platform.posix.popen
import platform.posix.stat

/** Open buffered UTF-8 input; decode after reading so a byte boundary never splits a character. */
actual fun openTextFile(path: String): CharSource =
    StringCharSource(openInput(path, requireRegular = false).use { it.readText() })

/** Open streamed binary input, retaining ownership of its file or decompressor until consumed or closed. */
actual fun openBinaryFile(path: String): ByteSource = openInput(path, requireRegular = true)

private fun openInput(path: String, requireRegular: Boolean): ByteSource {
    require('\u0000' !in path) { "File path contains a null character" }
    val extension = compressionExtension(path)
    if (extension == null) {
        val file = fopen(path, "rb") ?: error("Cannot open '$path'")
        return PosixByteSource(file) { fclose(file) }
    }
    if (requireRegular) requireRegularFile(path)
    val quoted = "'" + path.replace("'", "'\\''") + "'"
    val command = decompressors.getValue(extension).joinToString(" ") + " " + quoted
    val pipe = popen(command, "r") ?: error("Cannot run '$command'")
    return PosixByteSource(pipe) { exhausted ->
        val status = pclose(pipe)
        require(!exhausted || status == 0) { "Decompression command '$command' failed" }
    }
}

private fun requireRegularFile(path: String) = memScoped {
    val info = alloc<stat>()
    check(stat(path, info.ptr) == 0) { "Cannot inspect compressed input '$path'" }
    val kind = posixFileMode(info) and S_IFMT
    require(kind == S_IFREG) { "Compressed binary input must be a regular file: '$path'" }
}

// POSIX mode_t has a different width on Linux and Apple targets.
internal expect fun posixFileMode(info: stat): Int

private class PosixByteSource(
    private val file: CPointer<FILE>,
    private val closeInput: (exhausted: Boolean) -> Unit,
) : ByteSource {
    private val buffer = ByteArray(64 * 1024)
    private var done = false

    override fun next(): ByteArray? {
        if (done) return null
        val count = buffer.usePinned { fread(it.addressOf(0), 1u, buffer.size.toULong(), file) }.toInt()
        if (count == 0) {
            check(ferror(file) == 0) { "Reading input failed" }
            finish(exhausted = true)
            return null
        }
        return buffer.copyOf(count)
    }

    override fun close() = finish(exhausted = false)

    private fun finish(exhausted: Boolean) {
        if (done) return
        done = true
        closeInput(exhausted)
    }
}

private fun ByteSource.readText(): String {
    val chunks = ArrayList<ByteArray>()
    var total = 0
    while (true) {
        val chunk = next() ?: break
        check(total.toLong() + chunk.size <= Int.MAX_VALUE) { "Text input exceeds the supported buffer length" }
        chunks += chunk
        total += chunk.size
    }
    val all = ByteArray(total)
    var offset = 0
    for (chunk in chunks) {
        chunk.copyInto(all, offset)
        offset += chunk.size
    }
    return all.decodeToString()
}
