package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.profile.MpsPackedComponentCensus
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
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
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.nio.file.Files

fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(SourceTopologySuite, args, stdout = protocolOutput)
}

internal object SourceTopologySuite : BenchSuite {
    override fun describe() = BenchDescriptor("source-topology", "MPS row connectivity from verified input bytes")

    override fun plan(request: BenchRequest): List<BenchCase> {
        require(request.parameters.keys == setOf("cases"))
        val cases = BenchProtocol.json.decodeFromString<List<BenchCase>>(request.parameters.getValue("cases"))
        require(cases.isNotEmpty() && cases.map { it.id }.distinct().size == cases.size)
        return cases.map { case ->
            val input = case.inputs.single()
            require(input.root == BenchInputRoot.CORPUS && input.role == "model")
            require(input.sha256?.matches(Regex("[a-f0-9]{64}")) == true)
            require(case.attributes.getValue("problem").isNotBlank())
            case.copy(parameters = emptyMap(), resources = BenchResources(1, 2048, 120),
                attributes = case.attributes + ("recordSchema" to "source-topology-v1"))
        }
    }

    @Suppress("TooGenericExceptionCaught") // Keep independent parser refusals in the census.
    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val report = context.outputDirectory.resolve("source-topology.json")
        val input = case.inputs.single()
        val packed = requireNotNull(input.sha256)
        val name = case.attributes.getValue("problem")
        LabInputs.verify(case, context, cacheDirectory = null)
        val bytes = CorpusFiles.open(LabInputs.path(input, context).toFile()).use { it.readNBytes(16 * 1024 * 1024 + 1) }
        val plain = sha256(bytes)
        val details = try {
            require(bytes.size <= 16 * 1024 * 1024)
            MpsPackedComponentCensus.shape(Mps.parse(bytes.decodeToString()), name, packed, plain)
        } catch (failure: Exception) {
            buildJsonObject {
                put("problem", name)
                put("packed", packed)
                put("decoded", plain)
                put("outcome", failure::class.simpleName)
            }
        }
        Files.writeString(report, "$details\n")
        return BenchResult(case.id, BenchStatus.SUCCESS, details = details,
            artifacts = listOf(context.artifact("source-topology.json", "application/json")))
    }
}
