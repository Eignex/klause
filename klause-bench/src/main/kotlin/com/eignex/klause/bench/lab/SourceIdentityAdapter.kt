package com.eignex.klause.bench.lab

import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.json.ProblemJson
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchProtocol
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResources
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchStatus
import com.eignex.lab.bench.BenchSuite
import kotlinx.serialization.encodeToString
import kotlinx.serialization.json.buildJsonArray
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.io.InterruptedIOException
import java.nio.file.Files
import java.security.MessageDigest
import java.util.HexFormat

/** Plain-byte identities for selected, hash-verified lab inputs without model execution. */
fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(SourceIdentitySuite, args, stdout = protocolOutput)
}

internal object SourceIdentitySuite : BenchSuite {
    override fun describe() = BenchDescriptor("source-identity", "Decoded input hashes without solver execution")

    override fun plan(request: BenchRequest): List<BenchCase> {
        require(request.parameters.keys == setOf("cases"))
        val cases = BenchProtocol.json.decodeFromString<List<BenchCase>>(request.parameters.getValue("cases"))
        require(cases.size in 1..8 && cases.map { it.id }.distinct().size == cases.size)
        return cases.map { case ->
            val input = case.inputs.single()
            require(input.root == BenchInputRoot.CORPUS && input.role == "model")
            require(input.sha256?.matches(Regex("[a-f0-9]{64}")) == true)
            require(case.attributes.getValue("suite").isNotBlank() && case.attributes.getValue("problem").isNotBlank())
            case.copy(parameters = emptyMap(), resources = BenchResources(1, 2048, 300),
                attributes = case.attributes.filterKeys { !it.startsWith("lab") } +
                    mapOf("recordSchema" to "source-identity-v1"))
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val report = context.outputDirectory.resolve("source-identity.json")
        Files.deleteIfExists(report)
        val input = case.inputs.single()
        require(input.root == BenchInputRoot.CORPUS && input.role == "model" && input.sha256 != null)
        LabInputs.verify(case, context, cacheDirectory = null)
        val digest = MessageDigest.getInstance("SHA-256")
        var bytes = 0L
        CorpusFiles.open(LabInputs.path(input, context).toFile()).use { stream ->
            val buffer = ByteArray(64 * 1024)
            while (true) {
                if (Thread.currentThread().isInterrupted) throw InterruptedIOException("Source hashing interrupted")
                val count = stream.read(buffer)
                if (count < 0) break
                digest.update(buffer, 0, count)
                bytes += count
            }
        }
        val details = buildJsonObject {
            put("suite", case.attributes.getValue("suite"))
            put("problem", case.attributes.getValue("problem"))
            put("path", input.path)
            put("packedSha256", input.sha256)
            put("plainSha256", HexFormat.of().formatHex(digest.digest()))
            put("plainBytes", bytes)
            put("solverExecuted", false)
        }
        Files.writeString(report, "$details\n")
        require(input.path == "klause-generated-3843-v2/lineage-b.mps.zst")
        val expected = case.attributes.getValue("sourcePlainSha256")
        val decoded = CorpusFiles.open(LabInputs.path(input, context).toFile()).use { it.readNBytes(262_145) }
        require(decoded.size <= 262_144)
        require(HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(decoded)) == expected)
        val snapshot = originalLinearSnapshot(decoded.decodeToString(), expected)
        Files.writeString(context.outputDirectory.resolve("original-linear-snapshot.json"), "$snapshot\n")
        return BenchResult(case.id, BenchStatus.SUCCESS, details = details, artifacts = listOf(
            context.artifact("source-identity.json", "application/json"),
            context.artifact("original-linear-snapshot.json", "application/json"),
        ))
    }
}

private fun originalLinearSnapshot(text: String, hash: String): String {
    val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
    val original = Mps.parse(text, exact)
    val source = checkNotNull(original.toLinearSourceProblem())
    val ordinary = checkNotNull(Mps.parse(text).toLinearSourceProblem())
    val rowNames = original.constraints.map { it.name }
    require(source.variables.all { it.integer } && source.rows.all { it.indicator == null })
    require(rowNames.size == source.rows.size && rowNames.size == ordinary.rows.size)
    val declared = sourceSnapshot(source, rowNames)
    val projected = sourceSnapshot(ordinary, rowNames)
    val shape = SourceSetup.prepare(SourceSetupRequest(
        SourceAttachment(ordinary, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
        maximize = ordinary.objective?.sense == ObjectiveSense.MAXIMIZE,
    )).finiteShape()
    return buildJsonObject {
        put("sourcePlainSha256", hash)
        put("declared", declared)
        put("binary64Source", projected)
        put("canonicalIntegers", buildJsonArray {
            for (index in source.variables.indices) add(buildJsonObject {
                put("source", index)
                put("name", source.variables[index].name)
                put("canonical", shape.preparedPlan.integerCoordinate(index))
            })
        })
        put("canonical", ProblemJson().encodeToString(shape.problem))
    }.toString()
}

private fun rational(value: SemanticRational?): String? = value?.let { "${it.numerator}/${it.denominator}" }

private fun sourceSnapshot(source: LinearSourceProblem, names: List<String>) = buildJsonObject {
    put("columns", buildJsonArray {
        for (variable in source.variables) add(buildJsonObject {
            put("name", variable.name)
            put("integer", variable.integer)
            put("lower", rational(variable.lower))
            put("upper", rational(variable.upper))
        })
    })
    put("rows", buildJsonArray {
        for ((index, row) in source.rows.withIndex()) add(buildJsonObject {
            put("name", names[index])
            put("lower", rational(row.lower))
            put("upper", rational(row.upper))
            put("terms", buildJsonArray {
                for (term in row.terms) add(buildJsonObject {
                    put("column", term.column)
                    put("coefficient", rational(term.coefficient))
                })
            })
        })
    })
}
