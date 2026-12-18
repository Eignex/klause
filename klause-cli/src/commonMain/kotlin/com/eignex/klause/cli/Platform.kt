package com.eignex.klause.cli

import com.eignex.klause.cli.stats.CliDebugStats
import com.eignex.klause.config.KlauseConfig
import com.eignex.util.io.ByteSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.openBinaryFile
import com.eignex.util.io.openTextFile
import com.eignex.util.io.readTextFile
import com.eignex.util.process.processProperty
import com.eignex.util.runtime.diagnostics.compilationTimeMillis
import kotlin.coroutines.cancellation.CancellationException
import kotlin.time.TimeSource

internal fun platformDebugStats(): CliDebugStats = CliDebugStats(::compilationTimeMillis)

internal fun loadCliConfig(): KlauseConfig =
    KlauseConfig.fromProps(base = KlauseConfig.DEFAULT, lookup = ::processProperty)

internal fun openInputText(path: String): CharSource = if (path == "-") {
    StringCharSource(readStdinText())
} else {
    runIo("cannot open `$path`") { openTextFile(path) }
}

internal fun openInputBinary(path: String): ByteSource = if (path == "-") {
    usageError("binary input from stdin (`-`) is not supported; pass a file path")
} else {
    runIo("cannot open `$path`") { openBinaryFile(path) }
}

internal fun readInputText(path: String): String =
    runIo("cannot read `$path`") { readTextFile(path) }

private fun readStdinText(): String = buildString {
    while (true) {
        val line = readlnOrNull() ?: break
        append(line).append('\n')
    }
}

// Platform file I/O raises JVM IOException or Native runtime exceptions across targets.
@Suppress("TooGenericExceptionCaught")
private inline fun <T> runIo(context: String, block: () -> T): T = try {
    block()
} catch (error: CliUsageException) {
    throw error
} catch (error: CliIoException) {
    throw error
} catch (error: CancellationException) {
    throw error
} catch (error: Exception) {
    val detail = error.message?.takeIf { it.isNotBlank() }?.let { ": $it" }.orEmpty()
    throw CliIoException("$context$detail", error)
}

private val timeOrigin = TimeSource.Monotonic.markNow()

internal fun nowMillis(): Long = timeOrigin.elapsedNow().inWholeMilliseconds

internal fun fileName(path: String): String = path.substringAfterLast('/').substringAfterLast('\\')

private val compressionExtensions = setOf("xz", "gz", "bz2", "zst")

internal fun compressionExtension(path: String): String? =
    fileName(path).substringAfterLast('.', "").lowercase().takeIf { it in compressionExtensions }

internal fun fileExtension(path: String): String {
    val name = fileName(path)
    val last = name.substringAfterLast('.', "")
    return if (last.lowercase() in compressionExtensions) {
        name.substringBeforeLast('.').substringAfterLast('.', "")
    } else {
        last
    }
}
