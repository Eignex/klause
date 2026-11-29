package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.ExternalCollections
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.SolveEvidence
import com.eignex.klause.bench.runner.MiniZincCompileFailure
import com.eignex.klause.bench.runner.MiniZincCompatibility
import com.eignex.klause.bench.runner.MiniZincRunner
import com.eignex.klause.bench.source.CommittedCorpusIndexes
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.ir.Problem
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
import com.eignex.util.io.CharSource
import com.eignex.util.io.openTextFile
import kotlinx.serialization.Serializable
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.encodeToJsonElement
import kotlinx.serialization.json.put
import java.io.File
import javax.xml.stream.XMLInputFactory
import javax.xml.stream.XMLStreamConstants

/** Count open, mandatory, single-value occurrence factors after competition source lowering. */
fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(SingleValueCountCensusSuite, args, stdout = protocolOutput)
}

internal object SingleValueCountCensusSuite : BenchSuite {
    private val recordJson = Json { encodeDefaults = true }
    private val occurrencePredicate = Regex(
        """\b(?:(?:fzn|klause)_)?(?:count_eq|among|global_cardinality(?:_low_up)?|distribute)\b""",
    )

    override fun describe() = BenchDescriptor("single-value-count-census", "Single-value counts in lowered sources")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val parameters = request.parameters
        require(parameters.keys.all { it in setOf("suite", "names", "name-prefix", "batch-size", "compile-timeout-sec", "memory-mib") })
        require(CorpusFetcher.declaredInputs) { "Single-value count census requires hash-declared inputs" }
        val suite = parameters.getValue("suite")
        val collection = when (suite) {
            "mzn-bench" -> ExternalCollections.minizincChallenge.id
            "xcsp3-csp" -> ExternalCollections.xcsp3Csp.id
            "xcsp3-cop" -> ExternalCollections.xcsp3Cop.id
            else -> error("Unsupported competition suite: $suite")
        }
        val index = requireNotNull(CommittedCorpusIndexes.load(collection))
        val format = if (suite == "mzn-bench") Format.MINIZINC else Format.XCSP3
        val catalogId = if (suite == "mzn-bench") "mzn-bench-compatible-v1" else suite
        val dynamic = Catalog.dynamicSuites.single { it.id == catalogId }
        val names = parameters["names"]?.let { recordJson.decodeFromString<Set<String>>(it) }.orEmpty()
        val refs = Catalog.discovered(dynamic).filter {
            it.name.startsWith(parameters["name-prefix"].orEmpty()) && (names.isEmpty() || it.name in names)
        }
            .sortedBy { it.name }
        require(refs.isNotEmpty()) { "No competition instances match $suite and ${parameters["name-prefix"]}" }
        require(names.isEmpty() || refs.map { it.name }.toSet() == names) { "Census selection omitted a requested source" }
        val includes = index.files.filter { format == Format.MINIZINC && (names.isNotEmpty() || it.path.endsWith(".mzn")) }
            .groupBy { it.path.split('/').take(2).joinToString("/") }
        val batchSize = (parameters["batch-size"] ?: "12").toInt().also { require(it in 1..32) }
        val compileTimeout = (parameters["compile-timeout-sec"] ?: "25").toInt().also { require(it in 1..1200) }
        val memoryMiB = (parameters["memory-mib"] ?: "4096").toLong().also { require(it in 4096..32768) }
        return refs.chunked(batchSize).mapIndexed { batch, members ->
            val inputs = linkedMapOf<String, BenchInput>()
            fun input(path: String): String = "$collection/$path".also { key ->
                inputs.getOrPut(key) {
                    BenchInput(key, BenchInputRoot.CORPUS, "source", requireNotNull(index.entry(path)).sha256)
                }
            }
            val cases = members.map { ref ->
                val source = (ref.source as ProblemSource.External).relPath
                for (file in includes[ref.family].orEmpty()) input(file.path)
                CensusSource(ref.name, input(source), (ref.data as? ProblemSource.External)?.let { input(it.relPath) })
            }
            val key = "$suite/census/$batch"
            BenchCase(
                id = key,
                parameters = mapOf("sources" to recordJson.encodeToString(cases),
                    "compile-timeout-sec" to "$compileTimeout"),
                resources = BenchResources(1, memoryMiB, batchSize * (compileTimeout + 10L) + 30),
                inputs = inputs.values.toList(),
                attributes = mapOf("suite" to suite, "problem" to "census/$batch", "format" to format.name,
                    "comparisonKey" to key, "pairKey" to key, "recordSchema" to "single-value-count-census-v1"),
            )
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        LabInputs.verify(case, context)
        val format = Format.valueOf(case.attributes.getValue("format"))
        val declarations = case.inputs.associateBy { it.path }
        val sources = recordJson.decodeFromString<List<CensusSource>>(case.parameters.getValue("sources"))
        val report = context.outputDirectory.resolve("single-value-counts.jsonl").toFile()
        val compiler = MiniZincRunner(case.parameters.getValue("compile-timeout-sec").toInt())
        val scratch = context.outputDirectory.resolve("compiler-scratch").toFile()
        val records = report.bufferedWriter().use { writer ->
            sources.map { source ->
                val model = declarations.getValue(source.model)
                val data = source.data?.let(declarations::getValue)
                val path = LabInputs.path(model, context).toFile()
                val dataFile = data?.let { LabInputs.path(it, context).toFile() }
                val result = inspect(source, format, path, dataFile, compiler, scratch)
                val retained = result.copy(modelSha256 = model.sha256, dataSha256 = data?.sha256)
                writer.appendLine(recordJson.encodeToString(retained))
                writer.flush()
                retained
            }
        }
        return BenchResult(case.id, BenchStatus.SUCCESS, artifacts = listOf(context.artifact(report.name)),
            details = buildJsonObject {
                put("counts", recordJson.encodeToJsonElement(records))
                if (format == Format.MINIZINC) {
                    put("compilerIdentity", recordJson.encodeToJsonElement(MiniZincCompatibility.compiler))
                }
                put("solverExecuted", false)
            })
    }

    private fun inspect(
        source: CensusSource,
        format: Format,
        path: File,
        data: File?,
        compiler: MiniZincRunner,
        scratch: File,
    ): CensusResult {
        var compiledHash: String? = null
        try {
            if (format == Format.XCSP3) {
                if (!hasOccurrenceConstraint(path)) return CensusResult(source, "no-count-producer", Counts())
                return count(source, CorpusCharSource(path).use { Xcsp3.parse(it).problem })
            }
            val ref = ProblemRef(source.name, format, ProblemSource.Prepared(path), Category.OPTIMIZATION,
                Expected.Unknown, data = data?.let { ProblemSource.Prepared(it) })
            val fzn = compiler.compileFzn(ref, fresh = true, outputDirectory = scratch)
            try {
                compiledHash = SolveEvidence.flatZincContentHash(fzn)
                if (!fzn.useLines { lines -> lines.any(occurrencePredicate::containsMatchIn) }) {
                    return CensusResult(source, "no-count-producer", Counts(), compiledHash = compiledHash)
                }
                return count(source, openTextFile(fzn.path).use { parseFlatZinc(it).sourceProgram.problem })
                    .copy(compiledHash = compiledHash)
            } finally {
                compiler.outputFile(fzn).delete()
                fzn.delete()
            }
        } catch (failure: Exception) {
            if (failure is InterruptedException) throw failure
            val disposition = when (failure) {
                is MiniZincCompileFailure -> failure.incompatibility ?: "compiler-failure"

                else -> "frontend-failure"
            }
            return CensusResult(source, disposition, diagnostic = failure.toString().take(300),
                compiledHash = compiledHash)
        }
    }

    private fun hasOccurrenceConstraint(path: File): Boolean {
        val factory = XMLInputFactory.newFactory().apply {
            setProperty(XMLInputFactory.SUPPORT_DTD, false)
            setProperty(XMLInputFactory.IS_SUPPORTING_EXTERNAL_ENTITIES, false)
        }
        CorpusFiles.open(path).use { stream ->
            val xml = factory.createXMLStreamReader(stream)
            try {
                while (xml.hasNext()) {
                    if (xml.next() == XMLStreamConstants.START_ELEMENT &&
                        (xml.localName == "count" || xml.localName == "cardinality")
                    ) return true
                }
            } finally {
                xml.close()
            }
        }
        return false
    }

    private fun count(source: CensusSource, problem: Problem): CensusResult {
        var factors = 0
        var maxInputs = 0
        var variableCount = 0
        var fixedCount = 0
        var repeatedInputs = 0
        var holedInputs = 0
        for (factor in problem.factors) {
            if (factor !is GlobalCardinality || factor.closed || factor.presents.isNotEmpty() ||
                factor.cover.size != 1 || factor.xs.isEmpty()
            ) continue
            factors++
            maxInputs = maxOf(maxInputs, factor.xs.size)
            val countVar = factor.countVars?.single()
            val countDomain = countVar?.let(problem::intDomainOrNull)
            if (countVar != null && (countDomain == null || countDomain.min != countDomain.max)) variableCount++
            else fixedCount++
            val seen = HashSet<Int>()
            if (factor.xs.any { !seen.add(it) }) repeatedInputs++
            if (factor.xs.any { (problem.intDomainOrNull(it)?.holeCount ?: 0L) > 0L }) holedInputs++
        }
        return CensusResult(
            source,
            "lowered",
            Counts(factors, maxInputs, variableCount, fixedCount, repeatedInputs, holedInputs, problem.numFactors),
        )
    }
}

@Serializable
private data class CensusSource(val name: String, val model: String, val data: String? = null)

@Serializable
private data class Counts(
    val factors: Int = 0,
    val maxInputs: Int = 0,
    val variableCount: Int = 0,
    val fixedCount: Int = 0,
    val repeatedInputs: Int = 0,
    val holedInputs: Int = 0,
    val allFactors: Int? = null,
)

@Serializable
private data class CensusResult(
    val source: CensusSource,
    val status: String,
    val counts: Counts? = null,
    val modelSha256: String? = null,
    val dataSha256: String? = null,
    val compiledHash: String? = null,
    val diagnostic: String? = null,
)

private class CorpusCharSource(path: File) : CharSource {
    private val reader = CorpusFiles.open(path).bufferedReader()
    private val buffer = CharArray(64 * 1024)

    override fun next(): String? {
        val count = reader.read(buffer)
        return if (count < 0) null else String(buffer, 0, count)
    }

    override fun close() = reader.close()
}
