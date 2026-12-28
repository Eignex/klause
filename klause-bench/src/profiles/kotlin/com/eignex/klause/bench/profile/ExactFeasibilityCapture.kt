package com.eignex.klause.bench.profile

import com.eignex.klause.bench.metric.InstalledBuild
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntDisjointSet
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonArray
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.io.File
import java.lang.management.ManagementFactory
import java.util.concurrent.TimeUnit
import kotlin.time.Duration.Companion.milliseconds
import java.lang.reflect.Array as ReflectArray

internal object ExactFeasibilityCapture {
    @JvmStatic
    fun main(args: Array<String>) {
        val out = File(requireNotNull(System.getenv("OUT"))).apply { mkdirs() }
        if (System.getenv("KLAUSE_EXACT_CAPTURE_CHILD") != "1") {
            launch(args, out)
            return
        }
        val options = args.associate { it.substringBefore('=') to it.substringAfter('=') }
        require(options.keys == setOf("inspectJob", "captureSha256"))
        inspect(options, out)
    }

    private fun inspect(options: Map<String, String>, out: File) {
        val sourceJob = options.getValue("inspectJob").toLong().also { require(it > 0L) }
        val jobs = File(requireNotNull(System.getenv("JOB_DIR"))).canonicalFile.parentFile
        val path = jobs.resolve("$sourceJob/cases/0/out/complete.klexact").canonicalFile
        require(path.toPath().startsWith(jobs.toPath()) && path.length() in 1..16L * 1024 * 1024)
        val bytes = path.readBytes()
        require(sha256(bytes) == options.getValue("captureSha256"))
        val prefix = "com.eignex.klause.lp.engine."
        val companion = Class.forName(prefix + "LpExactCapture").getField("Companion").get(null)
        val capture = requireNotNull(call(companion, "decode", bytes))
        val state = requireNotNull(call(capture, "getInitialState"))
        Reports.writeJson(out.resolve("provenance.json").path, InstalledBuild.reference)
        out.resolve("shape.json").writeText(buildJsonObject {
            put("inspectionRevision", Reports.readGitSha())
            put("sourceJob", sourceJob)
            put("captureSha256", sha256(bytes))
            put("shape", shape(state))
            put("fixedAndComponents", components(state))
        }.toString())
        out.resolve("continuation.json").writeText(continuation(state).toString())
        val contextCompanion = Class.forName(prefix + "LpSolveContext").getField("Companion").get(null)
        val context = requireNotNull(call(contextCompanion, "getProduction"))
        val replay = Class.forName(prefix + "LpExactReplay").getField("INSTANCE").get(null)
        val started = System.nanoTime()
        val report = requireNotNull(call(replay, "replay", capture, context))
        val elapsed = System.nanoTime() - started
        val steps = call(report, "getSteps") as List<*>
        out.resolve("replay.json").writeText(buildJsonObject {
            put("inspectionRevision", Reports.readGitSha())
            put("captureSha256", sha256(bytes))
            put("coldReplayElapsedNs", elapsed)
            put("declinedEvent", call(report, "getDeclinedEventIndex")?.toString())
            put("originalWarmFactorsCaptured", false)
            put("sourceVerdictClaim", false)
            put("steps", buildJsonArray {
                for (step in steps) {
                    val current = requireNotNull(step)
                    val result = call(current, "getResult")
                    add(buildJsonObject {
                        put("accepted", call(current, "getAccepted") as Boolean)
                        put("verdict", result?.let { call(it, "getVerdict") }?.toString())
                        put("hasExactPoint", result?.let { call(it, "getExactPrimal") } != null)
                        put("continuation", result?.let { call(it, "getContinuation") }?.toString())
                    })
                }
            })
        }.toString())
    }

    internal fun continuation(
        state: Any,
        stop: ExecutionControl = ExecutionControl.after(10_000.milliseconds),
    ): JsonElement {
        val prefix = "com.eignex.klause.lp.engine."
        val exact = requireNotNull(call(state, "getModel"))
        val n = call(exact, "getN") as Int
        val m = call(exact, "getM") as Int
        val projection = Class.forName(prefix + "LpProjectionMeter").getConstructor().newInstance()
        val model = requireNotNull(call(state, "toWorkingModel", projection))
        val statusType = Class.forName(prefix + "VarStatus")
        val statuses = ReflectArray.newInstance(statusType, n + m)
        for (j in 0 until n + m) {
            val bounds = requireNotNull(call(requireNotNull(call(exact, "column", j)), "getBounds"))
            val name = when {
                j >= n -> "BASIC"
                call(bounds, "getFixed") == true -> "FIXED"
                call(bounds, "getLower") != null -> "AT_LOWER"
                call(bounds, "getUpper") != null -> "AT_UPPER"
                else -> "FREE"
            }
            ReflectArray.set(statuses, j, statusType.enumConstants.single { it.toString() == name })
        }
        val basis = Class.forName(prefix + "Basis").constructors.single { it.parameterCount == 8 }
            .newInstance(IntArray(m) { n + it }, statuses, true, null, 0L, m, n, null)
        val cache = Class.forName(prefix + "LpExactContinuationCache").getConstructor().newInstance()
        val kernel = "com.eignex.klause.simplex.exact."
        val limits = Class.forName(kernel + "ExactContinuationLimits").getConstructor().newInstance()
        val metrics = Class.forName(kernel + "ExactContinuationMetrics").getConstructor().newInstance()
        val method = Class.forName(prefix + "LpExactContinuationKt").declaredMethods.single {
            it.name == "continueExactLp" && it.parameterCount == 9
        }
        val started = System.nanoTime()
        val result = method.invoke(
            null, model, basis, cache, stop, limits, 20, true, metrics, false,
        )
        val elapsed = System.nanoTime() - started
        return buildJsonObject {
            put("revision", Reports.readGitSha())
            put("entry", "existing exact continuation and current full verifier; natural logical basis")
            put("sourceVerdictClaim", false)
            put("elapsedNs", elapsed)
            put("hasVerifiedPoint", call(result, "getWitness") != null)
            put("hasVerifiedConflict", call(result, "getConflict") != null)
            put("metrics", call(result, "getMetrics").toString())
        }
    }

    private fun components(state: Any): JsonElement {
        val model = requireNotNull(call(state, "getModel"))
        val n = call(model, "getN") as Int
        val m = call(model, "getM") as Int
        val fixed = BooleanArray(n) { j ->
            val column = requireNotNull(call(model, "column", j))
            call(requireNotNull(call(column, "getBounds")), "getFixed") == true
        }
        val sets = IntDisjointSet(n + m)
        val degrees = IntArray(m)
        for (j in 0 until n) {
            if (fixed[j]) continue
            val entries = call(model, "entries", j) as List<*>
            for (entry in entries) {
                val item = requireNotNull(entry)
                if (call(requireNotNull(call(item, "getNumber")), "getValue").toString() == "0") continue
                val row = call(item, "getRow") as Int
                degrees[row]++
                sets.union(n + row, j)
            }
        }
        val grouped = (0 until m).filter { degrees[it] > 0 }.groupBy { sets.find(n + it) }
        val constantRows = (0 until m).filter { degrees[it] == 0 }
        return buildJsonObject {
            put("fixedStructuralColumns", JsonArray((0 until n).filter { fixed[it] }.map(::JsonPrimitive)))
            put("constantRowsAfterSubstitution", JsonArray(constantRows.map(::JsonPrimitive)))
            put("constantRowsVerified", false)
            put("rowUnfixedDegrees", JsonArray(degrees.map(::JsonPrimitive)))
            put("components", buildJsonArray {
                for ((key, rows) in grouped) {
                    val columns = (0 until n).filter { !fixed[it] && sets.find(it) == key }
                    add(buildJsonObject {
                        put("rows", JsonArray(rows.map(::JsonPrimitive)))
                        put("columns", JsonArray(columns.map(::JsonPrimitive)))
                        put("denseCells", rows.size.toLong() * (columns.size.toLong() + 2L * rows.size + 1))
                    })
                }
            })
        }
    }

    private fun shape(state: Any): JsonElement {
        val model = requireNotNull(call(state, "getModel"))
        val n = call(model, "getN") as Int
        val m = call(model, "getM") as Int
        val total = call(model, "getNumVars") as Int
        val objective = requireNotNull(call(model, "getObjective"))
        val rows = requireNotNull(call(state, "getRows"))
        val rowEntries = call(rows, "entries") as List<*>
        val active = rowEntries.count { call(requireNotNull(it), "getActive") == true }
        val free = (0 until m).filter { row ->
            val column = requireNotNull(call(model, "column", n + row))
            val bounds = requireNotNull(call(column, "getBounds"))
            val cost = requireNotNull(call(objective, "cost", n + row))
            call(bounds, "getLower") == null && call(bounds, "getUpper") == null &&
                call(column, "getIntegral") == false && call(cost, "getValue").toString() == "0" &&
                call(requireNotNull(call(model, "row", row)), "getStrict") == false
        }
        val projected = m - free.size
        return buildJsonObject {
            put("structuralColumns", n)
            put("retainedRows", m)
            put("activeRows", active)
            put("totalColumns", total)
            put("denseCells", m.toLong() * (total.toLong() + m + 1))
            put("sharedLogicalCertificateCells", m.toLong() * (total.toLong() + 1))
            put("failsRows128", m > 128)
            put("failsColumns4096", total > 4096)
            put("failsCells65536", m.toLong() * (total.toLong() + m + 1) > 65536)
            put("freeZeroCostNonintegralLogicalRows", JsonArray(free.map(::JsonPrimitive)))
            put("candidateConstrainedRows", projected)
            put("candidateDenseCells", projected.toLong() * (n.toLong() + 2L * projected + 1))
            put("projectionApplied", false)
        }
    }

    private fun call(owner: Any, name: String, vararg arguments: Any?): Any? {
        val methods = owner.javaClass.methods.filter {
            it.name.substringBefore('$') == name && it.parameterCount == arguments.size
        }
        val method = methods.singleOrNull() ?: error("ambiguous or missing ${owner.javaClass.name}.$name")
        return method.invoke(owner, *arguments)
    }

    private fun launch(args: Array<String>, out: File) {
        val command = listOf(
            File(System.getProperty("java.home"), "bin/java").absolutePath,
            "-Xmx3g", "-XX:+UseSerialGC", "-XX:ActiveProcessorCount=1",
            "-Dklause.workspace.root=${CorpusFetcher.workspaceRoot()}",
            "-Dklause.bench.corpusCache=${CorpusFetcher.cacheRoot}",
            "-cp", System.getProperty("java.class.path"), javaClass.name,
        ) + args
        out.resolve("runtime.json").writeText(buildJsonObject {
            put("command", JsonArray(command.map(::JsonPrimitive)))
            put("parentOptions", ManagementFactory.getRuntimeMXBean().inputArguments.joinToString(" "))
        }.toString())
        val process = ProcessBuilder(command)
            .redirectOutput(out.resolve("child.stdout"))
            .redirectError(out.resolve("child.stderr"))
            .apply { environment()["KLAUSE_EXACT_CAPTURE_CHILD"] = "1" }.start()
        val completed = process.waitFor(120, TimeUnit.SECONDS)
        if (process.isAlive) {
            process.destroyForcibly()
            process.waitFor()
        }
        val exit = process.exitValue()
        out.resolve("child.exit").writeText("$exit\n")
        check(completed) { "capture child transport did not finish" }
        check(exit == 0) { "capture child failed" }
    }
}
