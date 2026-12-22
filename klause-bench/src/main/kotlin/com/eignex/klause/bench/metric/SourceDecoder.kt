package com.eignex.klause.bench.metric

import com.eignex.klause.bench.source.sha256Digest
import java.io.File
import java.io.IOException

internal object SourceDecoder {
    fun capture(checkActive: () -> Unit, path: String = System.getenv("PATH").orEmpty()): Map<String, String> {
        checkActive()
        val executable = path.split(File.pathSeparator).asSequence().map { File(it, "zstd") }
            .firstOrNull { it.isFile && it.canExecute() }?.canonicalFile
            ?: throw IOException("Compressed CLI delivery requires zstd on PATH")
        val digest = executable.inputStream().use { it.sha256Digest(checkActive = checkActive) }
        return mapOf("sourceDecoderExecutable" to executable.path,
            "sourceDecoderSha256" to digest.hex)
    }
}
