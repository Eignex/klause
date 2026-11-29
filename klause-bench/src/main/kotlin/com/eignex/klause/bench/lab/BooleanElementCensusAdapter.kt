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
import com.eignex.klause.factor.table.Element
import com.eignex.klause.formats.flatzinc.inspectBooleanElementEntries
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchProtocol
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

/** Count Boolean element entries in competition source lowering. */
fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(BooleanElementCensusSuite, args, stdout = protocolOutput)
}

internal object BooleanElementCensusSuite : BenchSuite {
    private val recordJson = Json { encodeDefaults = true }
    private val elementPredicate = Regex("""^\s*constraint\s+(array_(?:var_)?bool_element)\s*\(""")

    override fun describe() = BenchDescriptor("boolean-element-census", "Boolean element entries in lowered competition sources")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val parameters = request.parameters
        require(parameters.keys.all { it in setOf("suite", "names", "name-prefix", "batch-size", "compile-timeout-sec", "memory-mib") })
        require(CorpusFetcher.declaredInputs) { "Boolean element census requires hash-declared lab inputs" }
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
        val includes = index.files.filter { names.isNotEmpty() || it.path.endsWith(".mzn") }
            .groupBy { it.path.split('/').take(2).joinToString("/") }
        val batchSize = (parameters["batch-size"] ?: "12").toInt().also { require(it in 1..32) }
        val compileTimeout = (parameters["compile-timeout-sec"] ?: "25").toInt().also { require(it in 1..1200) }
        val memory = (parameters["memory-mib"] ?: "4096").toInt().also { require(it in 2048..16384) }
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
                ElementCensusSource(ref.name, input(source), (ref.data as? ProblemSource.External)?.let { input(it.relPath) })
            }
            val key = "$suite/census/$batch"
            BenchCase(
                id = key,
                parameters = mapOf("sources" to recordJson.encodeToString(cases),
                    "compile-timeout-sec" to "$compileTimeout"),
                resources = BenchResources(1, memory.toLong(), batchSize * (compileTimeout + 10L) + 30),
                inputs = inputs.values.toList(),
                attributes = mapOf("suite" to suite, "problem" to "census/$batch", "format" to format.name,
                    "comparisonKey" to key, "pairKey" to key, "recordSchema" to "boolean-element-census-v1"),
            )
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        LabInputs.verify(case, context)
        val format = Format.valueOf(case.attributes.getValue("format"))
        val declarations = case.inputs.associateBy { it.path }
        val sources = recordJson.decodeFromString<List<ElementCensusSource>>(case.parameters.getValue("sources"))
        val report = context.outputDirectory.resolve("boolean-elements.jsonl").toFile()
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
        source: ElementCensusSource,
        format: Format,
        path: File,
        data: File?,
        compiler: MiniZincRunner,
        scratch: File,
    ): ElementCensusResult {
        var compiledHash: String? = null
        try {
            if (format == Format.XCSP3) {
                if (!hasElement(path)) return ElementCensusResult(source, "no-element", ElementCensusCounts())
                return countXcsp3(source, path)
            }
            val ref = ProblemRef(source.name, format, ProblemSource.Prepared(path), Category.OPTIMIZATION,
                Expected.Unknown, data = data?.let { ProblemSource.Prepared(it) })
            val fzn = compiler.compileFzn(ref, fresh = true, outputDirectory = scratch)
            try {
                compiledHash = SolveEvidence.flatZincContentHash(fzn)
                // A constant-array predicate emits only its result view. A file without
                // variable-array predicates needs no declaration or constraint tree.
                var constantLookups = 0
                val hasVariableLookup = fzn.useLines { lines ->
                    lines.any { line ->
                        when (elementPredicate.find(line)?.groupValues?.get(1)) {
                            "array_var_bool_element" -> true
                            "array_bool_element" -> {
                                constantLookups++
                                false
                            }

                            else -> false
                        }
                    }
                }
                if (!hasVariableLookup) {
                    return ElementCensusResult(
                        source, "lowered", ElementCensusCounts(resultChannels = constantLookups),
                        compiledHash = compiledHash,
                    )
                }
                return countFlatZinc(source, fzn).copy(compiledHash = compiledHash)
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
            return ElementCensusResult(source, disposition, diagnostic = failure.toString().take(300),
                compiledHash = compiledHash)
        }
    }

    private fun hasElement(path: File): Boolean {
        val factory = XMLInputFactory.newFactory().apply {
            setProperty(XMLInputFactory.SUPPORT_DTD, false)
            setProperty(XMLInputFactory.IS_SUPPORTING_EXTERNAL_ENTITIES, false)
        }
        CorpusFiles.open(path).use { stream ->
            val xml = factory.createXMLStreamReader(stream)
            try {
                while (xml.hasNext()) {
                    if (xml.next() == XMLStreamConstants.START_ELEMENT && xml.localName == "element") return true
                }
            } finally {
                xml.close()
            }
        }
        return false
    }

    private fun countXcsp3(source: ElementCensusSource, path: File): ElementCensusResult {
        val lowered = ElementCorpusCharSource(path).use { Xcsp3.parse(it) }
        val problem = lowered.problem
        val declared = lowered.intVarNames.values.toHashSet()
        val lookups = problem.factors.filterIsInstance<Element>().filter { element ->
            element.arrIsVars && element.arr.all { entry ->
                val id = entry.toInt()
                val domain = problem.intDomainOrNull(id)
                id in declared && domain != null && domain.min >= 0L && domain.max <= 1L
            }
        }
        val distinct = HashSet<Int>()
        for (lookup in lookups) for (entry in lookup.arr) distinct.add(entry.toInt())
        val occurrences = lookups.sumOf { it.arr.size.toLong() }
        return ElementCensusResult(source, "lowered", ElementCensusCounts(
            width = lookups.maxOfOrNull { it.arr.size } ?: 0,
            lookups = lookups.size,
            occurrences = occurrences,
            distinctEntries = distinct.size,
            duplicateEntries = occurrences - distinct.size,
            factors = problem.numFactors,
        ))
    }

    private fun countFlatZinc(source: ElementCensusSource, path: File): ElementCensusResult {
        val entries = openTextFile(path.path).use(::inspectBooleanElementEntries)
        return ElementCensusResult(source, "lowered", ElementCensusCounts(
            width = entries[0].toInt(),
            lookups = entries[1].toInt(),
            occurrences = entries[2],
            distinctEntries = entries[3].toInt(),
            duplicateEntries = entries[2] - entries[3],
            entryChannels = entries[4].toInt(),
            resultChannels = entries[5].toInt(),
        ))
    }
}

@Serializable
private data class ElementCensusSource(val name: String, val model: String, val data: String? = null)

@Serializable
private data class ElementCensusCounts(
    val width: Int = 0,
    val lookups: Int = 0,
    val occurrences: Long = 0,
    val distinctEntries: Int = 0,
    val duplicateEntries: Long = 0,
    val entryChannels: Int = 0,
    val resultChannels: Int = 0,
    val factors: Int? = null,
)

@Serializable
private data class ElementCensusResult(
    val source: ElementCensusSource,
    val status: String,
    val counts: ElementCensusCounts? = null,
    val modelSha256: String? = null,
    val dataSha256: String? = null,
    val compiledHash: String? = null,
    val diagnostic: String? = null,
)

private class ElementCorpusCharSource(path: File) : CharSource {
    private val reader = CorpusFiles.open(path).bufferedReader()
    private val buffer = CharArray(64 * 1024)

    override fun next(): String? {
        val count = reader.read(buffer)
        return if (count < 0) null else String(buffer, 0, count)
    }

    override fun close() = reader.close()
}
