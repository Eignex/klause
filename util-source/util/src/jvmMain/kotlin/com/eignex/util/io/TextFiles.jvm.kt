package com.eignex.util.io

import java.io.File
import java.io.IOException
import java.io.InputStream
import java.io.Reader
import java.util.zip.GZIPInputStream

/** Open streamed UTF-8 input, retaining ownership of its file or decompressor until consumed or closed. */
actual fun openTextFile(path: String): CharSource = ReaderCharSource(openInput(path))

/** Open streamed binary input, retaining ownership of its file or decompressor until consumed or closed. */
actual fun openBinaryFile(path: String): ByteSource = InputByteSource(openInput(path))

private fun openInput(path: String): FileInput {
    val extension = compressionExtension(path) ?: return FileInput(File(path).inputStream())
    if (extension == "gz") {
        val input = File(path).inputStream()
        return try {
            FileInput(GZIPInputStream(input))
        } catch (failure: IOException) {
            input.close()
            throw failure
        }
    }
    val command = decompressors.getValue(extension) + path
    val process = ProcessBuilder(command).redirectError(ProcessBuilder.Redirect.DISCARD).start()
    return FileInput(
        process.inputStream,
        onEof = {
            val code = process.waitFor()
            require(code == 0) { "Decompressing '$path' via '${command[0]}' failed with exit code $code" }
        },
        onClose = { process.destroyForcibly().waitFor() },
    )
}

private class FileInput(
    val stream: InputStream,
    private val onEof: () -> Unit = {},
    private val onClose: () -> Unit = {},
) {
    var done: Boolean = false
        private set

    fun finish(input: AutoCloseable, exhausted: Boolean) {
        if (done) return
        done = true
        try {
            input.close()
        } finally {
            if (exhausted) onEof() else onClose()
        }
    }
}

private class ReaderCharSource(private val input: FileInput) : CharSource {
    private val reader: Reader = input.stream.bufferedReader()
    private val buffer = CharArray(64 * 1024)

    override fun next(): String? {
        if (input.done) return null
        val count = reader.read(buffer)
        if (count < 0) {
            input.finish(reader, exhausted = true)
            return null
        }
        return String(buffer, 0, count)
    }

    override fun close() = input.finish(reader, exhausted = false)
}

private class InputByteSource(private val input: FileInput) : ByteSource {
    private val buffer = ByteArray(64 * 1024)

    override fun next(): ByteArray? {
        if (input.done) return null
        val count = input.stream.read(buffer)
        if (count < 0) {
            input.finish(input.stream, exhausted = true)
            return null
        }
        return buffer.copyOf(count)
    }

    override fun close() = input.finish(input.stream, exhausted = false)
}
