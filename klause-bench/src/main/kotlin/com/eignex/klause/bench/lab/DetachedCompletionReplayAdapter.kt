package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.profile.NumericalResidualProfile
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.ir.SourceTolerance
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
import com.eignex.util.numbers.parseBigInt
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
    BenchCli.execute(DetachedCompletionReplaySuite, args, stdout = protocolOutput)
}

private object DetachedCompletionReplaySuite : BenchSuite {
    private const val PIPELINE = "com.eignex.klause.solver.pipeline."

    override fun describe() = BenchDescriptor("detached-completion-replay", "Check a frozen completed child")

    override fun plan(request: BenchRequest): List<BenchCase> {
        require(request.parameters.keys ==
            setOf("cases", "exact-basis", "dual-bound", "coupled-cycles", "premise-screen", "compose-cycles"))
        val exactBasis = request.parameters.getValue("exact-basis").toBooleanStrict()
        val dualBound = request.parameters.getValue("dual-bound").toBooleanStrict()
        val coupledCycles = request.parameters.getValue("coupled-cycles").toBooleanStrict()
        val premiseScreen = request.parameters.getValue("premise-screen").toBooleanStrict()
        val composeCycles = request.parameters.getValue("compose-cycles").toBooleanStrict()
        require(!dualBound || exactBasis)
        require(!coupledCycles || !dualBound)
        require(!premiseScreen || coupledCycles)
        require(!composeCycles || coupledCycles)
        val cases = BenchProtocol.json.decodeFromString<List<BenchCase>>(request.parameters.getValue("cases"))
        require(cases.size in 1..4 && cases.map { it.id }.distinct().size == cases.size)
        return cases.map { case ->
            val source = case.inputs.single()
            require(source.root == BenchInputRoot.CORPUS && source.role == "model" && source.sha256 != null)
            require(case.parameters.keys == setOf("frame", "frame-sha256", "capture", "capture-sha256", "plain-sha256"))
            require(case.attributes.getValue("suite") == "miplib3" && case.attributes.getValue("problem") == "modglob")
            case.copy(parameters = case.parameters + mapOf(
                "exact-basis" to exactBasis.toString(), "dual-bound" to dualBound.toString(),
                "coupled-cycles" to coupledCycles.toString(), "premise-screen" to premiseScreen.toString(),
                "compose-cycles" to composeCycles.toString()),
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
        val frameBytes = payload(case, "frame")
        val frameHash = sha256(frameBytes)
        require(frameBytes.size <= 1_048_576 && frameHash == case.parameters.getValue("frame-sha256"))
        val captureBytes = payload(case, "capture")
        val frame = Json.parseToJsonElement(frameBytes.decodeToString()).jsonObject
        val stop = ExecutionControl.after(60.seconds)
        val ten = SemanticRational.of(parseBigInt("1"), parseBigInt("10000000"))
        val semantics = SemanticOverrides(
            feasibilityTolerance = SourceTolerance(ten),
            optimalityTolerance = OptimalityTolerance(ten, SemanticRational.of(parseBigInt("1"), parseBigInt("10000"))),
            magnitudes = SourceMagnitudes(SemanticRational.of(parseBigInt("1" + "0".repeat(20))),
                SemanticRational.of(parseBigInt("1"), parseBigInt("1" + "0".repeat(16))),
                SemanticRational.of(parseBigInt("1" + "0".repeat(100)))),
        )
        val source = requireNotNull(Mps.parse(sourceBytes.decodeToString(), semantics)
            .toLinearSourceProblem(cancellation = stop))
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
            ?: error("frozen detached completion requires finite preparation")
        val companion = Class.forName(PIPELINE + "FiniteNumericalCompanions").getField("Companion").get(null)
        val capture = companion.javaClass.declaredMethods.single { it.name == "captureContext" }
            .apply { isAccessible = true }
        val working = capture.invoke(companion, preparation.problem, requireNotNull(preparation.objective), stop)
            as SourceProofContext
        val original = requireNotNull(NumericalResidualProfile.call(invocation, "getLinearSource"))
        val checker = Class.forName(PIPELINE + "FiniteIncumbentCompletionKt").methods.single {
            it.name == "incumbentCompletionCheck" && it.parameterTypes.first().simpleName == "PreparedLinearSource"
        }.invoke(null, original, NumericalResidualProfile.call(preparation, "getSourceMapping"))
        val replay = Class.forName(PIPELINE + "DetachedCompletionReplayKt").methods.single {
            it.name == "replayDetachedCompletion"
        }
        val output = replay.invoke(null, working, frame, captureBytes, checker,
            case.parameters.getValue("exact-basis").toBooleanStrict(),
            case.parameters.getValue("dual-bound").toBooleanStrict(),
            case.parameters.getValue("coupled-cycles").toBooleanStrict(),
            case.parameters.getValue("premise-screen").toBooleanStrict(),
            case.parameters.getValue("compose-cycles").toBooleanStrict(), stop) as JsonObject
        val details = buildJsonObject {
            put("sourceSha256", sourceHash)
            put("frameSha256", frameHash)
            put("captureSha256", sha256(captureBytes))
            put("replay", output)
        }
        Files.writeString(context.outputDirectory.resolve("detached-replay.json"), "$details\n")
        val status = if (output.getValue("status").jsonPrimitive.content == "FrameMismatch") BenchStatus.FAILED
        else BenchStatus.SUCCESS
        return BenchResult(case.id, status, details = details,
            artifacts = listOf(context.artifact("detached-replay.json", "application/json")))
    }

    private fun payload(case: BenchCase, name: String): ByteArray =
        GZIPInputStream(Base64.getDecoder().decode(case.parameters.getValue(name)).inputStream()).use {
            it.readNBytes(1_048_577)
        }.also {
            require(it.size <= 1_048_576 && sha256(it) == case.parameters.getValue("$name-sha256"))
        }
}
