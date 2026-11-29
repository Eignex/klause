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
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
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

/** Count order factors after competition source lowering. */
fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(OrderingCensusSuite, args, stdout = protocolOutput)
}

internal object OrderingCensusSuite : BenchSuite {
    private val recordJson = Json { encodeDefaults = true }
    private val orderPredicate = Regex(
        "^constraint\\s+(?:(?:fzn|klause)_)?(?:strictly_)?(?:increasing|decreasing)_(?:int|bool)\\s*\\(",
    )
    private val binaryImplication = Regex("^constraint bool_clause\\(\\[[^,\\]]+],\\[[^,\\]]+]\\)")

    override fun describe() = BenchDescriptor("ordering-census", "Order factors in lowered sources")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val parameters = request.parameters
        val supported = setOf("suite", "names", "name-prefix", "batch-size", "compile-timeout-sec", "keep-paths")
        require(parameters.keys.all { it in supported })
        require(CorpusFetcher.declaredInputs) { "Ordering census requires hash-declared lab inputs" }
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
        val keepPaths = parameters["keep-paths"]?.toBooleanStrict() ?: false
        require(!keepPaths || format == Format.MINIZINC && names.isNotEmpty())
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
                parameters = mapOf(
                    "sources" to recordJson.encodeToString(cases),
                    "compile-timeout-sec" to "$compileTimeout",
                    "keep-paths" to "$keepPaths",
                ),
                resources = BenchResources(1, 4096L, batchSize * (compileTimeout + 10L) + 30),
                inputs = inputs.values.toList(),
                attributes = mapOf("suite" to suite, "problem" to "census/$batch", "format" to format.name,
                    "comparisonKey" to key, "pairKey" to key, "recordSchema" to "ordering-census-v1"),
            )
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        LabInputs.verify(case, context)
        val format = Format.valueOf(case.attributes.getValue("format"))
        val declarations = case.inputs.associateBy { it.path }
        val sources = recordJson.decodeFromString<List<CensusSource>>(case.parameters.getValue("sources"))
        val report = context.outputDirectory.resolve("ordering.jsonl").toFile()
        val keepPaths = case.parameters.getValue("keep-paths").toBooleanStrict()
        val compiler = MiniZincRunner(case.parameters.getValue("compile-timeout-sec").toInt(), keepPaths = keepPaths)
        val scratch = context.outputDirectory.resolve("compiler-scratch").toFile()
        val records = report.bufferedWriter().use { writer ->
            sources.map { source ->
                val model = declarations.getValue(source.model)
                val data = source.data?.let(declarations::getValue)
                val path = LabInputs.path(model, context).toFile()
                val dataFile = data?.let { LabInputs.path(it, context).toFile() }
                val result = inspect(source, format, path, dataFile, compiler, scratch, keepPaths)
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
        keepPaths: Boolean,
    ): CensusResult {
        var compiledHash: String? = null
        try {
            if (format == Format.XCSP3) {
                if (!hasOrderedTag(path)) return CensusResult(source, "no-ordered-tag", Counts())
                return CensusResult(source, "lowered", count(CorpusCharSource(path).use { Xcsp3.parse(it).problem }, format))
            }
            val ref = ProblemRef(source.name, format, ProblemSource.Prepared(path), Category.OPTIMIZATION,
                Expected.Unknown, data = data?.let { ProblemSource.Prepared(it) })
            val fzn = compiler.compileFzn(ref, fresh = true, outputDirectory = scratch)
            try {
                compiledHash = SolveEvidence.flatZincContentHash(fzn)
                val attributed = if (keepPaths) booleanOrderPaths(fzn) else emptyMap()
                // A compiled file without these producers cannot lower to Increasing.
                if (!fzn.useLines { lines -> lines.any { orderPredicate.containsMatchIn(it.trimStart()) } }) {
                    return CensusResult(
                        source, "no-native-order", Counts(), compiledHash = compiledHash, booleanOrderPaths = attributed,
                    )
                }
                val problem = openTextFile(fzn.path).use { parseFlatZinc(it).sourceProgram.problem }
                return CensusResult(
                    source, "lowered", count(problem, format), compiledHash = compiledHash, booleanOrderPaths = attributed,
                )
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

    private fun booleanOrderPaths(fzn: File): Map<String, Int> = fzn.useLines { lines ->
        val counts = sortedMapOf<String, Int>()
        for (line in lines) {
            if (!line.startsWith("constraint ") || ":: mzn_path(" !in line || "|ca|fzn_increasing_bool;" !in line) {
                continue
            }
            val predicate = line.removePrefix("constraint ").substringBefore('(')
            val form = if (binaryImplication.containsMatchIn(line)) "binary-implication" else predicate
            counts.merge(form, 1, Int::plus)
        }
        counts
    }

    private fun hasOrderedTag(path: File): Boolean {
        val factory = XMLInputFactory.newFactory().apply {
            setProperty(XMLInputFactory.SUPPORT_DTD, false)
            setProperty(XMLInputFactory.IS_SUPPORTING_EXTERNAL_ENTITIES, false)
        }
        CorpusFiles.open(path).use { stream ->
            val xml = factory.createXMLStreamReader(stream)
            try {
                while (xml.hasNext()) {
                    if (xml.next() == XMLStreamConstants.START_ELEMENT && xml.localName == "ordered") return true
                }
            } finally {
                xml.close()
            }
        }
        return false
    }

    private fun count(problem: Problem, format: Format): Counts {
        val strictInt = sortedMapOf<Int, Int>()
        val nonStrictInt = sortedMapOf<Int, Int>()
        val bool = sortedMapOf<Int, Int>()
        var generatedChannels = 0L
        var negativeOccurrences = 0L
        var repeatOccurrences = 0L
        for ((index, factor) in problem.factors.withIndex()) {
            if (factor !is Increasing) continue
            val arity = factor.xs.size
            val channels = if (format == Format.MINIZINC) precedingChannels(problem, index, factor) else emptyList()
            if (channels.isEmpty()) {
                val integer = if (factor.strict) strictInt else nonStrictInt
                integer.merge(arity, 1, Int::plus)
            }
            // XCSP3 has integer declarations, so a non-strict order over 0/1 coordinates needs no baseline channels.
            if (!factor.strict && (channels.isNotEmpty() || format == Format.XCSP3 && factor.xs.all { v ->
                    problem.intBounds.lower(v) >= 0L && problem.intBounds.upper(v) <= 1L
                })
            ) {
                bool.merge(arity, 1, Int::plus)
                generatedChannels += channels.size
                negativeOccurrences += channels.count { it.integerConstants!!.bound == 0L }
                repeatOccurrences += if (channels.isEmpty()) arity - factor.xs.toSet().size else {
                    arity - channels.map { it.auxBoolVar to it.integerConstants!!.bound }.toSet().size
                }
            }
        }
        return Counts(strictInt, nonStrictInt, bool, generatedChannels, negativeOccurrences, repeatOccurrences)
    }

    private fun precedingChannels(problem: Problem, index: Int, chain: Increasing): List<ReifiedLinear> {
        if (index < chain.xs.size) return emptyList()
        val channels = (index - chain.xs.size until index).map { position ->
            val row = problem.factors[position] as? ReifiedLinear ?: return emptyList()
            val constants = row.integerConstants ?: return emptyList()
            if (row.op != LinearOp.EQ || row.vars.size != 1 || constants.coeffs.single() != 1L ||
                constants.bound !in 0L..1L
            ) return emptyList()
            row
        }
        val forwards = channels.indices.all { chain.xs[it] == channels[it].vars[0] }
        val backwards = channels.indices.all { chain.xs[it] == channels[channels.lastIndex - it].vars[0] }
        return if (forwards || backwards) channels else emptyList()
    }
}

@Serializable
private data class CensusSource(val name: String, val model: String, val data: String? = null)

@Serializable
private data class Counts(
    val strictIntegerArities: Map<Int, Int> = emptyMap(),
    val nonStrictIntegerArities: Map<Int, Int> = emptyMap(),
    val booleanArities: Map<Int, Int> = emptyMap(),
    val generatedChannels: Long = 0,
    val negativeOccurrences: Long = 0,
    val repeatOccurrences: Long = 0,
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
    val booleanOrderPaths: Map<String, Int> = emptyMap(),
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
