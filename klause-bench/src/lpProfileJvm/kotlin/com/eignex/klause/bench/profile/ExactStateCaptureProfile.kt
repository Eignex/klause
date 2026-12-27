package com.eignex.klause.bench.profile

import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpExactCapture
import com.eignex.klause.lp.engine.LpExactReplayEvent
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpReplaySettings
import com.eignex.klause.lp.engine.LpReplaySolverKind
import com.eignex.klause.simplex.exact.ContinuationDecline
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.solver.execution.PlannedSearch
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.OpenTheorySolveState
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.OpenTheoryStart
import com.eignex.klause.solver.pipeline.linear.theory
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.theory.qflra.ExactLiraSearchComponent
import com.eignex.klause.util.ExecutionControl
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonNull
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonArray
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.nio.file.Files
import java.nio.file.Path
import java.security.MessageDigest
import java.util.HexFormat
import java.util.IdentityHashMap
import kotlin.time.Duration.Companion.milliseconds

/** Captures the exact LP state of the first complete Boolean assignment whose continuation declines its dimension. */
object ExactStateCaptureProfile {
    /** Capture into the directory `args[0]` from the SMT-LIB file `args[1]`, whose SHA-256 is `args[2]`. */
    @JvmStatic
    fun main(args: Array<String>) {
        val (directory, source, expectedHash) = args
        val out = Files.createDirectories(Path.of(directory))
        val bytes = Files.newInputStream(Path.of(source)).use { it.readNBytes(MAX_SOURCE_BYTES + 1) }
        check(bytes.size <= MAX_SOURCE_BYTES) { "Profile source exceeds $MAX_SOURCE_BYTES bytes" }
        check(sha256(bytes) == expectedHash) { "Profile read a different SMT-LIB source than planned" }

        val stop = ExecutionControl.after(TIMEOUT_MS.milliseconds)
        val document = SmtLib.parse(bytes.decodeToString())
        require(document.embeddedObjectiveSense == null)
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(document, ProblemSettings()), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
            cancellation = stop,
        ))
        val request = (invocation.route as? SourceProblemRoute.OpenTheory)?.request
            ?: error("source did not select exact linear execution")
        val params = TheoryParams(timeout = stop, randomSeed = SEED)
        val begun = OpenTheoryPipeline.engineFor(request)
            .begin(params, OpenTheorySolveState(params), SearchNodePolicy.ExpandAll)
        val run = (begun as? OpenTheoryStart.Running)?.run ?: error("opening decided before an inspectable search")
        var result: OpenTheoryResult? = null
        val recorder = run.use {
            val theory = privateField<PlannedSearch>(it, "planned").theory as ExactLiraSearchComponent
            val recorder = CompleteStateRecorder(theory, privateField(theory, OBSERVER_FIELD))
            theory.javaClass.getDeclaredField(OBSERVER_FIELD).apply { isAccessible = true }.set(theory, recorder)
            while (result == null && !stop()) result = it.advance()
            recorder
        }

        val captured = recorder.captured ?: error("no complete dimension-declined state observed")
        val encoded = encode(captured.state)
        Files.write(out.resolve("source.smt2"), bytes)
        Files.write(out.resolve("complete.klexact"), encoded)
        Files.writeString(out.resolve("premises.json"), "${captured.premises}\n")
        val report = buildJsonObject {
            put("sourceSha256", expectedHash)
            put("captureSha256", sha256(encoded))
            put("entry", "diagnostic direct complete worker; no CLI or default portfolio equivalence")
            put("sourceVerdictClaim", false)
            put("containingTimeoutMs", TIMEOUT_MS)
            put("seed", SEED)
            put("processors", Runtime.getRuntime().availableProcessors())
            put("observerCaptureNs", captured.elapsedNs)
            put("rawResult", result?.javaClass?.simpleName)
            put("booleans", JsonArray(captured.booleans.map(::JsonPrimitive)))
        }
        Files.writeString(out.resolve("capture.json"), "$report\n")
    }

    private const val MAX_SOURCE_BYTES = 1024 * 1024
    private const val TIMEOUT_MS = 10_000
    private const val SEED = 3L
    private const val OBSERVER_FIELD = "primaryLpObserver"

    private class CapturedState(
        val state: LpExactState,
        val booleans: IntArray,
        val premises: JsonObject,
        val elapsedNs: Long,
    )

    // Forwards every observation and copies the state of the first complete assignment that declines on dimension.
    private class CompleteStateRecorder(
        private val theory: ExactLiraSearchComponent,
        private val observer: LpCertificationObserver,
    ) : LpCertificationObserver by observer {
        var captured: CapturedState? = null
            private set

        override fun observeContinuation(metrics: ExactContinuationMetrics) {
            observer.observeContinuation(metrics)
            if (captured != null || metrics.decline != ContinuationDecline.DIMENSION) return
            if (privateField<Int>(theory, "unassignedBooleans") != 0) return
            if (!privateField<Boolean>(theory, "completeTraversalObserved")) return
            val started = System.nanoTime()
            val lp = privateField<Lazy<LpPropagator>>(theory, "lpDelegate").value
            val state = requireNotNull(lp.state)
            val booleans = privateField<IntArray>(theory, "bools").copyOf()
            val boundPremises = premises(lp, state, privateField(theory, "context"))
            captured = CapturedState(state, booleans, boundPremises, System.nanoTime() - started)
        }
    }

    private fun premises(lp: LpPropagator, state: LpExactState, context: SearchContext): JsonObject {
        val seen = IdentityHashMap<SearchAtomPremise, Int>()
        val nodes = ArrayList<JsonElement>()
        fun visit(premise: SearchAtomPremise): Int {
            seen[premise]?.let { return it }
            check(nodes.size < 32768) { "premise capture exceeds its bound" }
            val id = nodes.size
            seen[premise] = id
            nodes.add(JsonNull)
            nodes[id] = when (premise) {
                is SearchAtomPremise.Asserted -> buildJsonObject {
                    val literal = context.atomLiteral(premise.decision)
                    put("decision", premise.decision.toString())
                    put("literal", literal?.let(::JsonPrimitive) ?: JsonNull)
                    put("currentValue", literal?.let { context.boolValue(it ushr 1) }?.let(::JsonPrimitive) ?: JsonNull)
                }
                is SearchAtomPremise.All -> buildJsonObject {
                    put("all", JsonArray(premise.premises.map { JsonPrimitive(visit(it)) }))
                }
                SearchAtomPremise.Unavailable -> buildJsonObject { put("unavailable", true) }
            }
            return id
        }
        val sides = buildJsonArray {
            for (column in 0 until state.model.numVars) {
                for (upper in listOf(false, true)) {
                    val premise = lp.activeBoundPremise(column, upper) ?: continue
                    add(buildJsonObject {
                        put("column", column)
                        put("upper", upper)
                        put("premise", visit(premise))
                    })
                }
            }
        }
        return buildJsonObject {
            put("sides", sides)
            put("nodes", JsonArray(nodes))
        }
    }

    private fun encode(state: LpExactState): ByteArray {
        val settings = LpReplaySettings(
            "complete-dimension-state", SEED, LpReplaySolverKind.PERSISTENT, componentSplit = false,
        )
        val bytes = LpExactCapture.capture(state, settings, listOf(LpExactReplayEvent.Solve())).encode()
        check(bytes.contentEquals(LpExactCapture.decode(bytes).encode())) { "exact state codec did not round trip" }
        return bytes
    }

    private inline fun <reified T : Any> privateField(owner: Any, name: String): T =
        owner.javaClass.getDeclaredField(name).apply { isAccessible = true }.get(owner) as T

    private fun sha256(bytes: ByteArray): String =
        HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes))
}
