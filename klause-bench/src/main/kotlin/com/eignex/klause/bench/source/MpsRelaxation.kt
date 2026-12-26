package com.eignex.klause.bench.source

import java.io.File
import java.nio.file.Files
import java.security.MessageDigest
import java.util.Locale

// Relaxes an MPS mixed-integer model to its continuous LP relaxation while preserving MPS default-bound semantics.
internal object MpsRelaxation {
    private val UNSUPPORTED_SECTIONS = setOf(
        "INDICATORS", "SOS", "GENCONS", "QUADOBJ", "QMATRIX", "QCMATRIX", "NLOBJ", "NLCONS",
    )
    private val VALUELESS_BOUNDS = setOf("FR", "MI", "PL", "BV")
    private val LOWER_BOUNDS = setOf("LO", "FX", "FR", "MI", "BV", "LI")
    private val UPPER_BOUNDS = setOf("UP", "FX", "FR", "PL", "BV", "UI", "SC", "SI")
    private val WHITESPACE = Regex("\\s+")

    fun resolve(source: File, directory: File = File(CorpusFetcher.cacheRoot, ".mps-relaxation")): File {
        val transformed = transform(CorpusFiles.readText(source))
        val hash = MessageDigest.getInstance("SHA-256").digest(transformed.toByteArray())
            .joinToString("") { "%02x".format(Locale.ROOT, it) }
        return File(directory, "$hash.mps").also { file ->
            if (!file.isFile) CorpusFiles.replace(file, "mps-") { Files.writeString(it, transformed) }
        }
    }

    private class BoundScan {
        val markerIntegers = LinkedHashSet<String>()
        val explicitLower = HashSet<String>()
        val explicitUpper = HashSet<String>()
        val semiColumns = HashSet<String>()
        var boundSet: String? = null
        var hasBoundsSection = false
    }

    fun transform(text: String): String {
        val lines = text.trimEnd('\n', '\r').lineSequence().toList()
        val scan = scan(lines)
        val defaultBinaryCols = scan.markerIntegers.filter { it !in scan.explicitLower && it !in scan.explicitUpper }
        val output = ArrayList<String>(lines.size + defaultBinaryCols.size + 2)
        val priorLower = HashSet<String>()
        var selectedBoundSet: String? = null
        var section = ""
        var emittedDefaultBounds = false

        fun emitDefaultBounds(boundSet: String?) {
            if (emittedDefaultBounds || defaultBinaryCols.isEmpty()) return
            emittedDefaultBounds = true
            val prefix = boundSet?.let { " $it" }.orEmpty()
            for (col in defaultBinaryCols) {
                output.add(" UP$prefix $col 1")
            }
        }

        for (line in lines) {
            if (line.isBlank() || line.startsWith('*')) {
                output.add(line)
                continue
            }
            val fields = fields(line)
            if (fields.isEmpty()) {
                output.add(line)
                continue
            }
            if (!line.first().isWhitespace()) {
                val nextSection = fields.first().uppercase(Locale.ROOT)
                require(nextSection !in UNSUPPORTED_SECTIONS) {
                    "MPS LP relaxation does not support section '$nextSection'"
                }
                if (section == "BOUNDS") emitDefaultBounds(selectedBoundSet ?: scan.boundSet)
                if (nextSection == "ENDATA" && !scan.hasBoundsSection && defaultBinaryCols.isNotEmpty()) {
                    output.add("BOUNDS")
                    emitDefaultBounds("BND")
                }
                section = nextSection
                output.add(line)
                continue
            }
            when (section) {
                "COLUMNS" -> if (!isIntegerMarker(fields)) output.add(line)

                "BOUNDS" -> {
                    val parsed = parseBoundLine(fields)
                    if (parsed.setName != null && selectedBoundSet == null) selectedBoundSet = parsed.setName
                    if (parsed.setName != null && parsed.setName != selectedBoundSet) continue
                    emitRelaxedBound(parsed, scan.semiColumns, priorLower, output)
                }

                else -> output.add(line)
            }
        }
        return output.joinToString("\n", postfix = "\n")
    }

    private fun scan(lines: List<String>): BoundScan {
        val result = BoundScan()
        var section = ""
        var inIntMarker = false
        for (line in lines) {
            if (line.isBlank() || line.startsWith('*')) continue
            val fields = fields(line)
            if (fields.isEmpty()) continue
            if (!line.first().isWhitespace()) {
                section = fields.first().uppercase(Locale.ROOT)
                if (section == "BOUNDS") result.hasBoundsSection = true
                continue
            }
            when (section) {
                "COLUMNS" -> {
                    val toggle = integerMarkerToggle(fields)
                    if (toggle != null) {
                        inIntMarker = toggle
                    } else if (inIntMarker) {
                        result.markerIntegers.add(fields.first())
                    }
                }

                "BOUNDS" -> {
                    val parsed = parseBoundLine(fields)
                    if (parsed.setName != null && result.boundSet == null) result.boundSet = parsed.setName
                    if (parsed.setName == null || parsed.setName == result.boundSet) {
                        if (parsed.type in LOWER_BOUNDS) result.explicitLower.add(parsed.col)
                        if (parsed.type in UPPER_BOUNDS) result.explicitUpper.add(parsed.col)
                        if (parsed.type == "SC" || parsed.type == "SI") result.semiColumns.add(parsed.col)
                    }
                }
            }
        }
        return result
    }

    private data class BoundLine(val type: String, val setName: String?, val col: String, val value: String?)

    private fun parseBoundLine(fields: List<String>): BoundLine {
        val type = fields[0].uppercase(Locale.ROOT)
        val valueless = type in VALUELESS_BOUNDS
        val columnAt = when {
            !valueless -> if (fields.size == 4) 2 else 1
            fields.size == 2 -> 1
            else -> 2
        }
        val setName = if (columnAt == 2) fields[1] else null
        val col = fields[columnAt]
        val value = if (!valueless) fields.last() else null
        return BoundLine(type, setName, col, value)
    }

    private fun emitRelaxedBound(
        bound: BoundLine,
        semiColumns: Set<String>,
        priorLower: MutableSet<String>,
        output: MutableList<String>,
    ) {
        val setPart = bound.setName?.let { " $it" }.orEmpty()
        val isSemi = bound.col in semiColumns
        val sign = parseBoundSign(bound.value)
        when (bound.type) {
            "BV" -> {
                output.add(" LO$setPart ${bound.col} 0")
                output.add(" UP$setPart ${bound.col} 1")
                priorLower.add(bound.col)
            }

            "LO", "LI" -> {
                val lowerValue = if (isSemi && sign > 0) "0" else bound.value
                output.add(" LO$setPart ${bound.col} $lowerValue")
                priorLower.add(bound.col)
            }

            "FX" -> {
                if (isSemi && sign > 0) {
                    output.add(" LO$setPart ${bound.col} 0")
                    output.add(" UP$setPart ${bound.col} ${bound.value}")
                } else {
                    output.add(" FX$setPart ${bound.col} ${bound.value}")
                }
                priorLower.add(bound.col)
            }

            "UI" -> {
                // MPS `UP` with a negative value clears the default lower bound 0, whereas `UI` keeps it.
                if (sign < 0 && bound.col !in priorLower) {
                    output.add(" LO$setPart ${bound.col} 0")
                    priorLower.add(bound.col)
                }
                output.add(" UP$setPart ${bound.col} ${bound.value}")
            }

            "SC", "SI" -> {
                if (bound.col !in priorLower) {
                    output.add(" LO$setPart ${bound.col} 0")
                    priorLower.add(bound.col)
                }
                output.add(" UP$setPart ${bound.col} ${bound.value}")
            }

            else -> {
                if (bound.type in LOWER_BOUNDS) priorLower.add(bound.col)
                val valPart = bound.value?.let { " $it" }.orEmpty()
                output.add(" ${bound.type}$setPart ${bound.col}$valPart")
            }
        }
    }

    private fun parseBoundSign(token: String?): Int {
        if (token == null) return 0
        val normalized = token.replace('D', 'E').replace('d', 'E')
        val parsed = normalized.toDoubleOrNull()?.takeIf { !it.isNaN() } ?: return 0
        if (parsed > 0.0) return 1
        if (parsed < 0.0) return -1
        val mantissa = normalized.removePrefix("-").removePrefix("+").substringBefore('E').substringBefore('e')
        if (mantissa.none { it in '1'..'9' }) return 0
        return if (normalized.startsWith('-')) -1 else 1
    }

    private fun isIntegerMarker(fields: List<String>): Boolean = integerMarkerToggle(fields) != null

    private fun integerMarkerToggle(fields: List<String>): Boolean? {
        if (fields.size !in 2..3) return null
        if (!fields[fields.size - 2].removeSurrounding("'").equals("MARKER", ignoreCase = true)) return null
        return when (fields.last().removeSurrounding("'").uppercase(Locale.ROOT)) {
            "INTORG" -> true
            "INTEND" -> false
            else -> null
        }
    }

    private fun fields(line: String): List<String> =
        line.trim().split(WHITESPACE).takeWhile { !it.startsWith('$') }
}
