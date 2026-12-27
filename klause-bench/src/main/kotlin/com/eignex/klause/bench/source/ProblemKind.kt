package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.InstanceClassifier
import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable
import java.io.File
import java.io.InterruptedIOException
import javax.xml.stream.XMLInputFactory
import javax.xml.stream.XMLStreamConstants
import javax.xml.stream.XMLStreamReader

// Classifies before sampling and without compilation, which keeps capped kind selections full. A corpus source takes
// its kind from the index, so a selection never fetches a collection, and an unknown kind fails instead of excluding
// or admitting the problem.
@Serializable
internal enum class ProblemKind(val label: String) {
    @SerialName("csp")
    CSP("csp"),

    @SerialName("cop")
    COP("cop"),
    ;

    companion object {
        private val OPB_OBJECTIVE = Regex("""^\s*(?:(?:min|max|soft)\s*:|\[)""")

        // Formats whose objective only the source text declares.
        private val FORMAT_BY_EXTENSION = mapOf(
            "opb" to Format.OPB,
            "wbo" to Format.OPB,
            "xml" to Format.XCSP3,
            "smt2" to Format.SMTLIB,
            "mps" to Format.MPS,
            "mzn" to Format.MINIZINC,
        )

        fun ofLabel(label: String): ProblemKind =
            requireNotNull(entries.firstOrNull { it.label == label }) { "unknown problem kind '$label'" }

        fun isCop(ref: ProblemRef): Boolean = when (ref.format) {
            Format.DIMACS, Format.JSON_SCHEMA, Format.IN_CODE -> false

            Format.WCNF -> true

            Format.LP, Format.AMPL_NL -> ref.category == Category.OPTIMIZATION

            Format.SMTLIB, Format.MPS, Format.MINIZINC, Format.OPB, Format.XCSP3 -> of(ref.source, ref.format) == COP
        }

        // Null for a file whose kind follows from its format or that is not a model.
        fun ofFile(file: File, includeDirs: List<File> = emptyList()): ProblemKind? =
            FORMAT_BY_EXTENSION[CorpusFiles.formatExtension(file).lowercase()]?.let { read(it, file, includeDirs) }

        private fun of(source: ProblemSource, format: Format): ProblemKind = when (source) {
            is ProblemSource.Prepared -> read(format, CorpusFetcher.resolve(source), source.includes)

            is ProblemSource.Vendored -> read(format, CorpusFetcher.resolve(source), emptyList())

            // The transformation removes every free row, the objective included.
            is ProblemSource.MpsFeasibility -> CSP

            // Relaxing integrality preserves the objective row.
            is ProblemSource.MpsRelaxation -> of(source.source, format)

            is ProblemSource.External -> external(source.collection, source.relPath, format)

            is ProblemSource.InCode -> error("$format source has no indexed kind")
        }

        private fun external(collection: ExternalCollection, relPath: String, format: Format): ProblemKind {
            val path = CorpusFiles.plainPath(relPath)
            CorpusFetcher.knownIndex(collection)?.entry(path)?.kind?.let { return it }
            val file = requireNotNull(CorpusFetcher.materialized(collection, relPath)) {
                "problem kind of '${collection.id}/$path' is unknown: the corpus index records none and the source " +
                    "is not materialized; regenerate the index with CommittedCorpusIndexes"
            }
            val root = File(CorpusFetcher.cacheRoot, collection.id)
            return read(format, file, collection.includeDirs.map { File(root, it) }.filter { it.isDirectory })
        }

        private fun read(format: Format, file: File, includeDirs: List<File>): ProblemKind {
            val objective = when (format) {
                Format.SMTLIB -> SmtObjective.read(file) != null

                Format.MPS -> MpsObjective.read(file) != null

                Format.MINIZINC -> FlatZincObjective.read(
                    InstanceClassifier.readMinizincWithIncludes(file, includeDirs).reader(),
                ) != null

                Format.OPB -> CorpusFiles.open(file).bufferedReader().useLines { lines ->
                    lines.any(OPB_OBJECTIVE::containsMatchIn)
                }

                Format.XCSP3 -> hasXcspObjective(file)

                else -> error("$format declares no objective in its source text")
            }
            return if (objective) COP else CSP
        }

        private fun hasXcspObjective(file: File): Boolean = CorpusFiles.open(file).use { input ->
            val factory = XMLInputFactory.newInstance().apply {
                setProperty(XMLInputFactory.SUPPORT_DTD, false)
                setProperty(XMLInputFactory.IS_SUPPORTING_EXTERNAL_ENTITIES, false)
            }
            val reader = factory.createXMLStreamReader(input)
            try {
                hasXcspObjective(reader)
            } finally {
                reader.close()
            }
        }

        private fun hasXcspObjective(reader: XMLStreamReader): Boolean {
            var objectivesDepth = 0
            while (reader.hasNext()) {
                if (Thread.currentThread().isInterrupted) {
                    throw InterruptedIOException("XCSP3 objective scan interrupted")
                }
                val event = reader.next()
                if (event == XMLStreamConstants.START_ELEMENT) {
                    when (reader.localName) {
                        "instance" -> if (reader.getAttributeValue(null, "type") == "COP") return true
                        "objectives" -> objectivesDepth++
                        "objective" -> return true
                        "minimize", "maximize" -> if (objectivesDepth > 0) return true
                    }
                } else if (event == XMLStreamConstants.END_ELEMENT &&
                    reader.localName == "objectives" && objectivesDepth > 0
                ) {
                    objectivesDepth--
                }
            }
            return false
        }
    }
}
