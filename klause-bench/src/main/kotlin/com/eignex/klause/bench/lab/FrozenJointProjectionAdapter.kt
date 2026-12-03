package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.profile.NumericalFrontierSnapshot
import com.eignex.klause.bench.profile.NumericalResidualProfile
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.Sample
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
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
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
import kotlinx.serialization.json.jsonArray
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
    BenchCli.execute(FrozenJointProjectionSuite, args, stdout = protocolOutput)
}

private object FrozenJointProjectionSuite : BenchSuite {
    private const val PIPELINE = "com.eignex.klause.solver.pipeline."

    override fun describe() = BenchDescriptor("frozen-joint-projection", "A funded comparison on a frozen Joint opening")

    override fun plan(request: BenchRequest): List<BenchCase> {
        require(request.parameters.keys == setOf("cases", "projected", "seed-delivery"))
        val projected = request.parameters.getValue("projected").toBooleanStrict()
        val delivery = request.parameters.getValue("seed-delivery").toBooleanStrict()
        val cases = BenchProtocol.json.decodeFromString<List<BenchCase>>(request.parameters.getValue("cases"))
        require(cases.size in 1..4 && cases.map { it.id }.distinct().size == cases.size)
        return cases.map { case ->
            val source = case.inputs.single()
            require(source.root == BenchInputRoot.CORPUS && source.role == "model" && source.sha256 != null)
            require(case.parameters.keys == setOf("frame", "frame-sha256", "plain-sha256"))
            require(case.attributes.getValue("suite") == "miplib3" && case.attributes.getValue("problem") == "pk1")
            case.copy(parameters = case.parameters + mapOf("projected" to projected.toString(),
                    "seed-delivery" to delivery.toString()),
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
            ?: error("frozen Joint projection requires finite preparation")
        val companion = Class.forName(PIPELINE + "FiniteNumericalCompanions").getField("Companion").get(null)
        val capture = companion.javaClass.declaredMethods.single { it.name == "captureContext" }
            .apply { isAccessible = true }
        val working = capture.invoke(companion, preparation.problem, requireNotNull(preparation.objective), stop)
            as SourceProofContext
        val original = requireNotNull(NumericalResidualProfile.call(invocation, "getLinearSource"))
        val checker = Class.forName(PIPELINE + "FiniteIncumbentCompletionKt").methods.single {
            it.name == "incumbentCompletionCheck" && it.parameterTypes.first().simpleName == "PreparedLinearSource"
        }.invoke(null, original, NumericalResidualProfile.call(preparation, "getSourceMapping"))
        val system = NumericalFrontierSnapshot.system(working).toString()
        val systemHash = sha256(system.encodeToByteArray())
        val output = replay(working, checker, frame, systemHash, sourceHash, seed,
            case.parameters.getValue("projected").toBooleanStrict(),
            case.parameters.getValue("seed-delivery").toBooleanStrict())
        val details = buildJsonObject {
            put("sourceSha256", sourceHash)
            put("frameSha256", frameHash)
            put("workingSystemSha256", systemHash)
            put("replay", output)
        }
        Files.writeString(context.outputDirectory.resolve("frozen-closure.json"), "$details\n")
        val status = if (output.getValue("status").jsonPrimitive.content == "FrameMismatch") BenchStatus.FAILED
        else BenchStatus.SUCCESS
        return BenchResult(case.id, status, details = details,
            artifacts = listOf(context.artifact("frozen-closure.json", "application/json")))
    }

    private fun replay(working: SourceProofContext, checker: Any, frame: JsonObject, systemHash: String,
        sourceHash: String, seed: Long, projected: Boolean, delivery: Boolean,
    ): JsonObject {
        fun field(name: String) = frame.getValue(name).jsonPrimitive.content
        if (field("sourceSha256") != sourceHash || field("seed").toLong() != seed ||
            field("systemSha256") != systemHash
        ) return buildJsonObject {
            put("status", "FrameMismatch")
            put("expectedWorkingSystemSha256", field("systemSha256"))
        }
        require(frame.getValue("sourceLower").jsonArray.isEmpty() && frame.getValue("sourceUpper").jsonArray.isEmpty())
        val stored = frame.getValue("center").jsonObject
        require(stored.getValue("bools").jsonArray.isEmpty())
        val ints = stored.getValue("ints").jsonArray.map { it.jsonPrimitive.content.toLong() }.toLongArray()
        val reals = stored.getValue("reals").jsonArray.map { rational(it.jsonPrimitive.content) }
        val center = Sample(BooleanArray(0), ints, DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals)
        val conditions = frame.getValue("proposalPins").jsonObject
        val lower = conditions.getValue("lower").jsonArray
        require(lower == conditions.getValue("upper").jsonArray && conditions.getValue("bools").jsonArray.isEmpty())
        val pins = lower.map {
            val pin = it.jsonObject
            require(pin.getValue("value").jsonPrimitive.content == "0")
            pin.getValue("id").jsonPrimitive.content.toInt()
        }.toIntArray()
        val cutoff = rational(field("cutoff"))
        require(cutoff == rational(field("centerValue")))
        val type = Class.forName(PIPELINE + "JointMixedReplaySource")
        val binding = type.declaredConstructors.single().newInstance(working, checker)
        val report = type.methods.single { it.name == "compareProjected" }.invoke(binding, center, pins, cutoff,
            field("availableWork").toLong(), field("remainingAllocation").toLong(),
            field("remainingOperations").toInt(), minOf(1_000_000_000L, field("ownerRemainingNs").toLong()),
            projected, delivery)
        val point = NumericalResidualProfile.call(report, "getCheckedPoint") as Sample?
        return buildJsonObject {
            put("status", "Completed")
            put("stats", NumericalResidualProfile.json(NumericalResidualProfile.call(report, "getStats")))
            put("outcomes", NumericalResidualProfile.json(NumericalResidualProfile.call(report, "getOutcomes")))
            if (point != null) {
                put("checkedWitness", buildJsonObject {
                    put("ints", NumericalResidualProfile.json(point.ints))
                    put("reals", NumericalResidualProfile.json(point.exactReals?.map { it.toString() }))
                })
            }
        }
    }

    private fun rational(value: String): BigFraction = BigFraction.of(
        parseBigInt(value.substringBefore('/')),
        value.substringAfter('/', "").takeIf { it.isNotEmpty() }?.let(::parseBigInt) ?: BIG_ONE,
    )
}
