package com.eignex.klause.bench.profile

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionPolicy
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.util.ExecutionControl
import com.sun.management.OperatingSystemMXBean
import kotlinx.serialization.json.buildJsonArray
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.io.File
import java.lang.management.ManagementFactory
import kotlin.time.Duration.Companion.seconds

internal object WarmedArithmeticPortfolioProfile {
    @JvmStatic
    fun main(args: Array<String>) {
        require(args.size == 2)
        val (name, expectedHash) = args
        val ref = Catalog.uncapped("miplib3").problems.single { it.name == name }
        val bytes = CorpusFiles.open(CorpusFetcher.resolve(ref.source)).use { it.readBytes() }
        val sourceHash = sha256(bytes)
        require(sourceHash == expectedHash)
        val text = bytes.decodeToString()
        val cpu = ManagementFactory.getOperatingSystemMXBean() as? OperatingSystemMXBean
        val compiler = ManagementFactory.getCompilationMXBean()?.takeIf { it.isCompilationTimeMonitoringSupported }
        val output = File(requireNotNull(System.getenv("OUT"))).apply { mkdirs() }
        output.resolve("warm-portfolio.jsonl").bufferedWriter().use { records ->
            repeat(10) { pass ->
                val seeds = if (pass % 2 == 0) listOf(5L, 7L) else listOf(7L, 5L)
                for (seed in seeds) {
                    val order = if (pass % 2 == 0) listOf(false, true) else listOf(true, false)
                    for (ordinary in order) {
                        val stop = ExecutionControl.after(60.seconds)
                        val options = ExecutionOptions.parse(buildList {
                            add("portfolio-progress=false")
                            add("arithmetic-learning-allocation-bytes=8388608")
                            if (!ordinary) {
                                add("integer-row-learning=false")
                                add("pb-learning=false")
                            }
                        })
                        val started = System.nanoTime()
                        val cpuBefore = cpu?.processCpuTime
                        val compileBefore = compiler?.totalCompilationTime
                        val source = requireNotNull(Mps.parse(text).toLinearSourceProblem(cancellation = stop))
                        val invocation = SourceSetup.prepare(SourceSetupRequest(
                            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE,
                            FiniteEngine.BACKTRACK, maximize = source.objective?.sense == ObjectiveSense.MAXIMIZE,
                            cancellation = stop,
                        ))
                        val solveStarted = System.nanoTime()
                        val budget = NodeBudget(30_000)
                        val request = SourceExecutionRequest(invocation, SourceExecutionPolicy(), options,
                            cores = 1, randomSeed = seed, nodeBudget = budget, timeout = stop, cancellation = stop)
                        var objective: String? = null
                        val publications = ArrayList<Pair<String, String>>()
                        val callbacks = SourceExecutionCallbacks(onLinearSourceIncumbent = {
                            objective = it.objective?.toString()
                        }, finite = FiniteSolveCallbacks({}, {
                            publications += it.workerLabel to requireNotNull(objective)
                        }))
                        val result = SourceSetup.execute(request, callbacks) as SourceExecutionResult.Finite
                        val finished = System.nanoTime()
                        val cpuAfter = cpu?.processCpuTime
                        val compileAfter = compiler?.totalCompilationTime
                        val completed = result.result.outcome as FiniteSolveOutcome.Completed
                        val record = buildJsonObject {
                            put("revision", Reports.readGitSha())
                            put("sourceSha256", sourceHash)
                            put("seed", seed)
                            put("arm", if (ordinary) "automatic-linear" else "clause")
                            put("pass", pass)
                            put("warmup", pass < 4)
                            put("setupNs", solveStarted - started)
                            put("executionNs", finished - solveStarted)
                            put("cpuNs", if (cpuBefore != null && cpuAfter != null && cpuBefore >= 0L)
                                cpuAfter - cpuBefore else null)
                            put("compilationMs", if (compileBefore != null && compileAfter != null)
                                compileAfter - compileBefore else null)
                            put("chargedNodes", budget.spent)
                            put("nativeConclusion", result.linearSource?.conclusion?.name)
                            put("exactObjective", result.linearSource?.incumbent?.objective?.toString())
                            put("integerConsumed", completed.stats.search.learning["learningIntegerConsumed"] ?: 0L)
                            put("publications", buildJsonArray {
                                publications.forEach { (worker, value) ->
                                    add(buildJsonObject {
                                        put("worker", worker)
                                        put("objective", value)
                                    })
                                }
                            })
                        }
                        records.appendLine(record.toString())
                    }
                }
            }
        }
    }
}
