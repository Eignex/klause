@file:Suppress("INVISIBLE_REFERENCE", "INVISIBLE_MEMBER")

package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.ExternalCollections
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.SolveEvidence
import com.eignex.klause.bench.runner.MiniZincCompatibility
import com.eignex.klause.bench.runner.MiniZincCompileFailure
import com.eignex.klause.bench.runner.MiniZincRunner
import com.eignex.klause.bench.source.CommittedCorpusIndexes
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.structural.ComparisonClauseFold
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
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
import com.eignex.util.io.useSource
import kotlinx.serialization.Serializable
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.encodeToJsonElement
import kotlinx.serialization.json.put
import java.io.File

/** Count comparison disjunctions in competition source lowering. */
fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(ComparisonClauseCensusSuite, args, stdout = protocolOutput)
}

internal object ComparisonClauseCensusSuite : BenchSuite {
    private val recordJson = Json { encodeDefaults = true }

    override fun describe() =
        BenchDescriptor("comparison-clause-census", "Comparison disjunctions in lowered competition sources")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val parameters = request.parameters
        val options = setOf("suite", "names", "name-prefix", "batch-size", "compile-timeout-sec", "memory-mib")
        require(parameters.keys.all { it in options })
        require(CorpusFetcher.declaredInputs) { "Comparison clause census requires hash-declared lab inputs" }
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
        require(names.isEmpty() || refs.map { it.name }.toSet() == names) {
            "Census selection omitted a requested source"
        }
        val includes = index.files.filter { format == Format.MINIZINC }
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
                val data = (ref.data as? ProblemSource.External)?.let { input(it.relPath) }
                ClauseCensusSource(ref.name, input(source), data)
            }
            val key = "$suite/census/$batch"
            BenchCase(
                id = key,
                parameters = mapOf("sources" to recordJson.encodeToString(cases),
                    "compile-timeout-sec" to "$compileTimeout"),
                resources = BenchResources(1, memory.toLong(), batchSize * (compileTimeout + 120L) + 30),
                inputs = inputs.values.toList(),
                attributes = mapOf("suite" to suite, "problem" to "census/$batch", "format" to format.name,
                    "comparisonKey" to key, "pairKey" to key, "recordSchema" to "comparison-clause-census-v1"),
            )
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        LabInputs.verify(case, context)
        val format = Format.valueOf(case.attributes.getValue("format"))
        val declarations = case.inputs.associateBy { it.path }
        val sources = recordJson.decodeFromString<List<ClauseCensusSource>>(case.parameters.getValue("sources"))
        val report = context.outputDirectory.resolve("comparison-clauses.jsonl").toFile()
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

    @Suppress("TooGenericExceptionCaught")
    private fun inspect(
        source: ClauseCensusSource,
        format: Format,
        path: File,
        data: File?,
        compiler: MiniZincRunner,
        scratch: File,
    ): ClauseCensusResult {
        var compiledHash: String? = null
        try {
            if (format == Format.XCSP3) {
                var directCount = 0
                var directWidth = 0
                var directTerms = 0L
                val lowered = ClauseCorpusCharSource(path).use { chars ->
                    Xcsp3.parseComparisonExperiment(chars, comparisonCandidate = { width ->
                        directCount++
                        directWidth = maxOf(directWidth, width)
                        directTerms += width
                    })
                }
                return ClauseCensusResult(source, "lowered", count(
                    lowered.problem, lowered.objective?.toLinearObjective(), directWidth, directCount, directTerms,
                ))
            }
            val ref = ProblemRef(source.name, format, ProblemSource.Prepared(path), Category.OPTIMIZATION,
                Expected.Unknown, data = data?.let { ProblemSource.Prepared(it) })
            val fzn = compiler.compileFzn(ref, fresh = true, outputDirectory = scratch)
            try {
                compiledHash = SolveEvidence.flatZincContentHash(fzn)
                val lowered = openTextFile(fzn.path).useSource { parseFlatZinc(it) }
                return ClauseCensusResult(
                    source, "lowered", count(lowered.problem, lowered.linearObjective()), compiledHash = compiledHash,
                )
            } finally {
                compiler.outputFile(fzn).delete()
                fzn.delete()
            }
        } catch (failure: InterruptedException) {
            throw failure
        } catch (failure: MiniZincCompileFailure) {
            return ClauseCensusResult(
                source,
                failure.incompatibility ?: "compiler-failure",
                diagnostic = failure.toString().take(1200),
                compiledHash = compiledHash,
            )
        } catch (failure: Exception) {
            return ClauseCensusResult(source, "frontend-failure", diagnostic = failure.toString().take(1200),
                compiledHash = compiledHash)
        }
    }

    private fun count(
        problem: Problem,
        objective: LinearObjective?,
        directWidth: Int = 0,
        directCount: Int = 0,
        directTerms: Long = 0L,
    ): ClauseCensusCounts {
        val objectiveBools = objective?.boolWeights?.withIndex()?.filter { it.value != 0L }
            ?.mapTo(hashSetOf()) { it.index }.orEmpty()
        val candidates = ComparisonClauseFold.foldSource(problem, objectiveBoolVars = objectiveBools).addedFactors
        val sourceWidth = candidates.maxOfOrNull { (it as ComparisonClause).vars.size } ?: 0
        return ClauseCensusCounts(maxOf(sourceWidth, directWidth), candidates.size + directCount,
            directCount, directWidth, directTerms, problem.numFactors)
    }
}

@Serializable
private data class ClauseCensusSource(val name: String, val model: String, val data: String? = null)

@Serializable
private data class ClauseCensusCounts(
    val width: Int,
    val foldable: Int,
    val xcsp3Direct: Int,
    val xcsp3DirectWidth: Int,
    val xcsp3DirectTerms: Long,
    val loweredFactors: Int,
)

@Serializable
private data class ClauseCensusResult(
    val source: ClauseCensusSource,
    val status: String,
    val counts: ClauseCensusCounts? = null,
    val modelSha256: String? = null,
    val dataSha256: String? = null,
    val compiledHash: String? = null,
    val diagnostic: String? = null,
)

private class ClauseCorpusCharSource(path: File) : CharSource {
    private val reader = CorpusFiles.open(path).bufferedReader()
    private val buffer = CharArray(64 * 1024)

    override fun next(): String? {
        val count = reader.read(buffer)
        return if (count < 0) null else String(buffer, 0, count)
    }

    override fun close() = reader.close()
}
