package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.metric.InstanceClassifier
import com.eignex.klause.bench.source.CommittedCorpusFeatures
import com.eignex.klause.bench.source.CommittedCorpusIndexes
import com.eignex.klause.bench.source.CorpusFeatureEntry
import com.eignex.klause.bench.source.CorpusFeatureTable
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResources
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchStatus
import com.eignex.lab.bench.BenchSuite
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.nio.file.Files
import java.nio.file.StandardCopyOption.REPLACE_EXISTING

/** Offline feature-table generation over hash-verified lab corpus inputs without solver execution. */
fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(CorpusFeaturesSuite, args, stdout = protocolOutput)
}

internal object CorpusFeaturesSuite : BenchSuite {
    override fun describe() = BenchDescriptor(
        "corpus-features",
        "Classify committed-index corpus models from lab-verified inputs without solver execution",
    )

    override fun plan(request: BenchRequest): List<BenchCase> {
        val collection = requireNotNull(request.parameters["collection"]?.takeIf(String::isNotBlank)) {
            "collection parameter is required"
        }
        val index = requireNotNull(CommittedCorpusIndexes.load(collection)) {
            "no committed corpus index for '$collection'"
        }
        val filterPaths = request.parameters["paths"]
            ?.split(',')
            ?.map(String::trim)
            ?.filter(String::isNotEmpty)
            ?.toSet()
        val inputs = index.files
            .filter { !it.path.endsWith(CorpusFiles.SUFFIX) }
            .filter { filterPaths == null || it.path in filterPaths }
            .filter { entry ->
                val ext = entry.path.substringAfterLast('.', "")
                val format = CommittedCorpusFeatures.formatForExtension(ext)
                format != null && !(format == Format.SMTLIB && collection.startsWith("smtlib-qf_"))
            }
            .sortedBy { it.path }
            .map { entry -> BenchInput("$collection/${entry.path}", BenchInputRoot.CORPUS, "model", entry.sha256) }
        require(inputs.isNotEmpty()) { "collection '$collection' has no source-dependent models" }
        return listOf(
            BenchCase(
                id = "corpus-features/$collection",
                parameters = mapOf("collection" to collection),
                resources = BenchResources(1, 2048, 600),
                inputs = inputs,
                attributes = mapOf(
                    "suite" to "corpus-features",
                    "problem" to collection,
                    "collection" to collection,
                    "recordSchema" to "corpus-features-v1",
                ),
            ),
        )
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val collection = case.parameters.getValue("collection")
        val prefix = "$collection/"
        LabInputs.verify(case, context, cacheDirectory = null)
        val entries = case.inputs.map { input ->
            require(input.root == BenchInputRoot.CORPUS && input.path.startsWith(prefix))
            val relPath = input.path.removePrefix(prefix)
            val ext = relPath.substringAfterLast('.', "")
            val format = requireNotNull(CommittedCorpusFeatures.formatForExtension(ext)) {
                "unsupported model extension: $relPath"
            }
            val file = LabInputs.path(input, context).toFile()
            val features = InstanceClassifier.classifyFile(format, file)
            CorpusFeatureEntry(relPath, features.structure, features.logic, features.themes)
        }
        val table = CorpusFeatureTable(collection, entries)
        CommittedCorpusFeatures.write(table, context.outputDirectory.toFile())
        val artifactRel = "${CommittedCorpusFeatures.DIRECTORY}/$collection.tsv.gz"
        val flatTarget = context.outputDirectory.resolve("$collection.tsv.gz")
        Files.copy(context.outputDirectory.resolve(artifactRel), flatTarget, REPLACE_EXISTING)
        val details = buildJsonObject {
            put("collection", collection)
            put("models", entries.size)
            put("unclassified", entries.count { it.themes.isEmpty() })
            put("solverExecuted", false)
        }
        return BenchResult(
            case.id,
            BenchStatus.SUCCESS,
            details = details,
            artifacts = listOf(context.artifact("$collection.tsv.gz", "application/gzip")),
        )
    }
}
