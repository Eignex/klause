package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.profile.NumericalResidualProfile
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionPolicy
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.util.ExecutionControl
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
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put
import java.nio.file.Files
import java.util.Base64
import java.util.zip.GZIPInputStream
import kotlin.time.Duration.Companion.seconds

fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(SparseClosureReplaySuite, args, stdout = protocolOutput)
}

private object SparseClosureReplaySuite : BenchSuite {
    private const val PIPELINE = "com.eignex.klause.solver.pipeline."

    override fun describe() = BenchDescriptor("sparse-closure-replay", "Exact verification of a frozen working frame")

    override fun plan(request: BenchRequest): List<BenchCase> {
        require(request.parameters.keys == setOf("cases", "recourse", "interval", "alternate", "bundle", "delta",
            "borrow-pairs"))
        val recourse = request.parameters.getValue("recourse").toBooleanStrict()
        val interval = request.parameters.getValue("interval").toBooleanStrict()
        val alternate = request.parameters.getValue("alternate").toBooleanStrict()
        val bundle = request.parameters.getValue("bundle").toBooleanStrict()
        val delta = request.parameters.getValue("delta").toBooleanStrict()
        val borrowPairs = request.parameters.getValue("borrow-pairs").toBooleanStrict()
        val cases = BenchProtocol.json.decodeFromString<List<BenchCase>>(request.parameters.getValue("cases"))
        require(cases.size in 1..4 && cases.map { it.id }.distinct().size == cases.size)
        return cases.map { case ->
            val source = case.inputs.single()
            require(source.root == BenchInputRoot.CORPUS && source.role == "model" && source.sha256 != null)
            require(case.parameters.keys == setOf("frame", "frame-sha256", "plain-sha256"))
            require(case.attributes.getValue("suite") == "miplib3" && case.attributes.getValue("problem") == "modglob")
            case.copy(parameters = case.parameters + mapOf("recourse" to recourse.toString(),
                "interval" to interval.toString(), "alternate" to alternate.toString(), "bundle" to bundle.toString(),
                "delta" to delta.toString(), "borrow-pairs" to borrowPairs.toString()),
                resources = BenchResources(1, 4096, 90))
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        LabInputs.verify(case, context, cacheDirectory = null)
        val sourceBytes = CorpusFiles.open(LabInputs.path(case.inputs.single(), context).toFile()).use {
            it.readNBytes(1_048_577)
        }
        val sourceHash = sha256(sourceBytes)
        require(sourceBytes.size <= 1_048_576 && sourceHash == case.parameters.getValue("plain-sha256"))
        val frameBytes = GZIPInputStream(Base64.getDecoder().decode(case.parameters.getValue("frame")).inputStream())
            .use { it.readNBytes(1_048_577) }
        val frameHash = sha256(frameBytes)
        require(frameBytes.size <= 1_048_576 && frameHash == case.parameters.getValue("frame-sha256"))
        val frame = Json.parseToJsonElement(frameBytes.decodeToString()).jsonObject
        val stop = ExecutionControl.after(60.seconds)
        val source = requireNotNull(Mps.parse(sourceBytes.decodeToString()).toLinearSourceProblem(cancellation = stop))
        val seed = case.attributes.getValue("seed").toLong()
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED,
            maximize = source.objective?.sense == ObjectiveSense.MAXIMIZE, cancellation = stop))
        val policy = SourceExecutionPolicy()
        val prepared = SourceSetup.execute(SourceExecutionRequest(invocation, policy, ExecutionOptions.parse(emptyList()),
            finiteRequest = { shape ->
                policy.finiteRequest(shape, FiniteEngine.MIXED,
                    cancellation = stop, randomSeed = seed, prepareOnly = true)
            },
            randomSeed = seed, timeout = stop, cancellation = stop))
        val preparation = (prepared as? SourceExecutionResult.Finite)?.result?.preparation
            ?: error("frozen sparse closure requires finite preparation")
        val companion = Class.forName(PIPELINE + "FiniteNumericalCompanions").getField("Companion").get(null)
        val capture = companion.javaClass.declaredMethods.single { it.name == "captureContext" }
            .apply { isAccessible = true }
        val working = capture.invoke(companion, preparation.problem, requireNotNull(preparation.objective), stop)
            as SourceProofContext
        val original = requireNotNull(NumericalResidualProfile.call(invocation, "getLinearSource"))
        val checker = Class.forName(PIPELINE + "FiniteIncumbentCompletionKt").methods.single {
            it.name == "incumbentCompletionCheck" && it.parameterTypes.first().simpleName == "PreparedLinearSource"
        }.invoke(null, original, NumericalResidualProfile.call(preparation, "getSourceMapping"))
        val replay = Class.forName(PIPELINE + "SparseClosureReplayKt").methods.single { it.name == "replaySparseClosure" }
        val output = replay.invoke(null, working, frame, checker,
            case.parameters.getValue("recourse").toBooleanStrict(),
            case.parameters.getValue("interval").toBooleanStrict(),
            case.parameters.getValue("alternate").toBooleanStrict(),
            case.parameters.getValue("bundle").toBooleanStrict(),
            case.parameters.getValue("delta").toBooleanStrict(),
            case.parameters.getValue("borrow-pairs").toBooleanStrict(), stop) as JsonObject
        val details = buildJsonObject {
            put("sourceSha256", sourceHash)
            put("frameSha256", frameHash)
            put("replay", output)
        }
        Files.writeString(context.outputDirectory.resolve("frozen-closure.json"), "$details\n")
        val status = if (output.getValue("status").jsonPrimitive.content == "FrameMismatch") BenchStatus.FAILED
        else BenchStatus.SUCCESS
        return BenchResult(case.id, status, details = details,
            artifacts = listOf(context.artifact("frozen-closure.json", "application/json")))
    }
}
