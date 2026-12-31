package com.eignex.klause.bench.source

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
