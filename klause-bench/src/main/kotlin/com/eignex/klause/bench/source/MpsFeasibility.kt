package com.eignex.klause.bench.source

import java.io.BufferedReader
import java.io.File

internal object MpsFeasibility {
    fun resolve(source: File): File =
        transformedMps(source, File(CorpusFetcher.cacheRoot, ".mps-feasibility"), ::transform)

    // The verified model can exceed the harness heap. The worker owns a private directory for this case.
    fun resolve(source: File, directory: File): File {
        val target = File(directory, "feasibility.mps")
        CorpusFiles.replace(target, "mps-") { pending ->
            pending.toFile().bufferedWriter().use { output ->
                transform({ CorpusFiles.open(source).bufferedReader() }, output)
            }
        }
        return target
    }

    fun transform(text: String): String = buildString {
        transform({ text.reader().buffered() }, this)
    }

    private class Rows {
        val free = HashSet<String>()
        var anchor: String? = null
    }

    private fun scan(lines: Sequence<String>): Rows {
        val rows = Rows()
        var section = ""
        for (line in lines) {
            if (line.isBlank() || line.startsWith('*')) continue
            val fields = mpsFields(line)
            if (!line.first().isWhitespace()) {
                section = fields.first()
                if (section == "COLUMNS") break
            } else if (section == "ROWS") {
                if (fields.first() == "N") {
                    rows.free.add(fields[1])
                } else if (rows.anchor == null) {
                    rows.anchor = fields[1]
                }
            }
        }
        return rows
    }

    private fun transform(open: () -> BufferedReader, output: Appendable) {
        val rows = open().useLines(::scan)
        // An objective-only column must retain its bounds and integrality after its coefficients are removed.
        val anchor = rows.anchor ?: generateSequence("KLAUSE_ZERO") { "${it}_" }
            .first { name -> open().useLines { lines -> lines.none { mpsFields(it).contains(name) } } }
        open().useLines { lines -> write(lines, rows, anchor, output) }
    }

    @Suppress("CyclomaticComplexMethod")
    private fun write(lines: Sequence<String>, rows: Rows, anchor: String, output: Appendable) {
        val selectedSets = HashMap<String, String>()
        var section = ""
        // Keep internal blank lines but normalize trailing line endings for the delivered model hash.
        var emptyLines = 0
        for (line in lines) {
            if (line.isEmpty()) {
                emptyLines++
                continue
            }
            repeat(emptyLines) { output.appendLine() }
            emptyLines = 0
            if (line.isBlank() || line.startsWith('*')) {
                output.appendLine(line)
                continue
            }
            val fields = mpsFields(line)
            if (!line.first().isWhitespace()) {
                section = fields.first()
                if (section == "OBJSENSE" || section == "OBJNAME") continue
                output.appendLine(line)
                if (section == "ROWS" && rows.anchor == null) output.appendLine(" E $anchor")
                continue
            }
            when (section) {
                "OBJSENSE", "OBJNAME" -> Unit
                "ROWS" -> if (fields.first() != "N") output.appendLine(line)
                "COLUMNS" -> {
                    if (fields.any { it.trim('\'') == "MARKER" }) {
                        output.appendLine(line)
                    } else {
                        val pairs = fields.drop(1).chunked(2).filter { it.first() !in rows.free }
                        val coefficients = pairs.flatten().ifEmpty { listOf(anchor, "0") }.joinToString(" ")
                        output.appendLine(" ${fields.first()} $coefficients")
                    }
                }
                "RHS", "RANGES" -> {
                    val namedSet = fields.size % 2 == 1
                    // The first set is the applied one, so dropping its free-row entries must not promote a later set.
                    if (namedSet && selectedSets.getOrPut(section) { fields.first() } != fields.first()) continue
                    val pairs = fields.drop(if (namedSet) 1 else 0).chunked(2).filter { it.first() !in rows.free }
                    if (pairs.isNotEmpty()) {
                        val prefix = if (namedSet) listOf(fields.first()) else emptyList()
                        output.appendLine(" " + (prefix + pairs.flatten()).joinToString(" "))
                    }
                }
                else -> output.appendLine(line)
            }
        }
    }
}
