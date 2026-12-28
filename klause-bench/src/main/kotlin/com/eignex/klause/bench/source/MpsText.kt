package com.eignex.klause.bench.source

import com.eignex.klause.bench.metric.sha256
import java.io.File
import java.nio.file.Files

private val WHITESPACE = Regex("\\s+")

internal fun mpsFields(line: String): List<String> = line.trim().split(WHITESPACE).takeWhile { !it.startsWith('$') }

// True opens an integer block, false closes it, and null is any other line.
internal fun mpsIntegerMarker(fields: List<String>): Boolean? {
    if (fields.size !in 2..3) return null
    if (!fields[fields.size - 2].removeSurrounding("'").equals("MARKER", ignoreCase = true)) return null
    return when (fields.last().removeSurrounding("'").uppercase()) {
        "INTORG" -> true
        "INTEND" -> false
        else -> null
    }
}

// Named by its content, so every reader of the same transformed model shares one file.
internal fun transformedMps(source: File, directory: File, transform: (String) -> String): File {
    val transformed = transform(CorpusFiles.readText(source))
    return File(directory, "${sha256(transformed.toByteArray())}.mps").also { file ->
        if (!file.isFile) CorpusFiles.replace(file, "mps-") { Files.writeString(it, transformed) }
    }
}
