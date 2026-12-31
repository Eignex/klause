package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.InstanceClassifier
import com.eignex.klause.ir.ObjectiveSense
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
            Format.DIMACS, Format.JSON_SCHEMA -> false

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

            is ProblemSource.External -> external(source.collection, source.relPath, format)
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
            val sense = if (format == Format.MINIZINC) {
                FlatZincObjective.read(InstanceClassifier.readMinizincWithIncludes(file, includeDirs).reader())
            } else {
                objective(format, file)
            }
            return if (sense != null) COP else CSP
        }

        fun objective(format: Format, file: File): ObjectiveSense? = when (format) {
            Format.SMTLIB -> SmtObjective.read(file)
            Format.MPS -> MpsObjective.read(file)
            Format.WCNF -> ObjectiveSense.MINIMIZE
            Format.OPB -> CorpusFiles.open(file).bufferedReader().useLines { lines ->
                ObjectiveSense.MINIMIZE.takeIf { lines.any(OPB_OBJECTIVE::containsMatchIn) }
            }
            Format.XCSP3 -> xcspObjective(file)
            else -> null
        }

        private fun xcspObjective(file: File): ObjectiveSense? = CorpusFiles.open(file).use { input ->
            val factory = XMLInputFactory.newInstance().apply {
                setProperty(XMLInputFactory.SUPPORT_DTD, false)
                setProperty(XMLInputFactory.IS_SUPPORTING_EXTERNAL_ENTITIES, false)
            }
            val reader = factory.createXMLStreamReader(input)
            try {
                xcspObjective(reader)
            } finally {
                reader.close()
            }
        }

        private fun xcspObjective(reader: XMLStreamReader): ObjectiveSense? {
            var declared = false
            var objectivesDepth = 0
            while (reader.hasNext()) {
                if (Thread.currentThread().isInterrupted) {
                    throw InterruptedIOException("XCSP3 objective scan interrupted")
                }
                val event = reader.next()
                if (event == XMLStreamConstants.START_ELEMENT) {
                    when (reader.localName) {
                        "instance" -> if (reader.getAttributeValue(null, "type") == "COP") declared = true
                        "objectives" -> objectivesDepth++
                        "objective" -> declared = true
                        "minimize" -> if (objectivesDepth > 0) return ObjectiveSense.MINIMIZE
                        "maximize" -> if (objectivesDepth > 0) return ObjectiveSense.MAXIMIZE
                    }
                } else if (event == XMLStreamConstants.END_ELEMENT &&
                    reader.localName == "objectives" && objectivesDepth > 0
                ) {
                    objectivesDepth--
                }
            }
            return ObjectiveSense.MINIMIZE.takeIf { declared }
        }
    }
}
