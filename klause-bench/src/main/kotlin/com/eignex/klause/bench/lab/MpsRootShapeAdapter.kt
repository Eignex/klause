package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.profile.MpsLpAdmission
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FinitePipeline
import com.eignex.klause.solver.pipeline.FinitePipelineRequest
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchStatus
import com.eignex.lab.bench.BenchSuite
import com.sun.management.ThreadMXBean
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.lang.management.ManagementFactory
import java.lang.reflect.InvocationTargetException
import java.nio.file.Files
import kotlin.time.Duration.Companion.milliseconds

/** Collect structural data from a hash-declared MPS root without starting a search portfolio. */
fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(MpsRootShapeSuite, args, stdout = protocolOutput)
}

internal object MpsRootShapeSuite : BenchSuite {
    override fun describe() = BenchDescriptor("mps-root-shape", "Prepared MPS root layout without search")

    override fun plan(request: BenchRequest): List<BenchCase> = KlauseLabSuite.plan(request).map { case ->
        val input = case.inputs.single()
        require(case.attributes["format"] == Format.MPS.name && input.role == "model" &&
            input.root == BenchInputRoot.CORPUS && input.sha256 != null)
        require(case.resources.cpus == 1 && case.parameters.getValue("timeout-ms").toLong() in 1L..60_000L)
        case.copy(attributes = case.attributes + ("recordSchema" to "mps-root-shape-v1"))
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val input = case.inputs.single()
        LabInputs.verify(case, context, cacheDirectory = null)
        val bytes = CorpusFiles.open(LabInputs.path(input, context).toFile()).use { it.readBytes() }
        val durationMs = case.parameters.getValue("timeout-ms").toLong()
        val seed = case.parameters.getValue("seed").toLong()
        val stop = ExecutionControl.after(durationMs.milliseconds)
        val detail = buildJsonObject {
            put("revision", Reports.readGitSha())
            put("suite", case.attributes.getValue("suite"))
            put("problem", case.attributes.getValue("problem"))
            put("packedSha256", input.sha256)
            put("plainSha256", sha256(bytes))
            put("plainBytes", bytes.size)
            put("searchExecuted", false)
            put("seed", seed)
            put("deadlineMs", durationMs)
            put("inspection", inspect(bytes, stop, seed))
        }
        Files.writeString(context.outputDirectory.resolve("root-shape.json"), "$detail\n")
        return BenchResult(case.id, BenchStatus.SUCCESS, details = detail,
            artifacts = listOf(context.artifact("root-shape.json", "application/json")))
    }

    private fun inspect(bytes: ByteArray, stop: ExecutionControl, seed: Long): JsonObject = buildJsonObject {
        val source = Mps.parse(bytes.decodeToString()).toLinearSourceProblem(cancellation = stop)
        if (source == null || stop()) {
            put("outcome", "SOURCE_INTERRUPTED")
            return@buildJsonObject
        }
        val semantics = source.semantics.effective
        put("numericAuthority", semantics.numericAuthority.name)
        semantics.feasibilityTolerance?.let {
            put("feasibilityAbsolute", "${it.absolute.numerator}/${it.absolute.denominator}")
            put("feasibilityRelative", "${it.relative.numerator}/${it.relative.denominator}")
        }
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED,
            maximize = source.objective?.sense == ObjectiveSense.MAXIMIZE, cancellation = stop,
        ))
        put("route", invocation.route::class.simpleName)
        val route = invocation.route as? SourceProblemRoute.Finite
        if (route == null || stop()) {
            put("outcome", if (stop()) "SOURCE_INTERRUPTED" else "NON_FINITE_ROUTE")
            return@buildJsonObject
        }
        val budget = PresolveBudget(1_650_000_000L)
        val prepared = FinitePipeline.prepare(FinitePipelineRequest(
            route.problem, FiniteEngine.MIXED, invocation.finiteShape().linearObjective,
            cancellation = stop, solveCancellation = stop, presolveBudget = budget, randomSeed = seed,
            preparedPlan = route.preparedPlan, numericalLp = true,
        ))
        put("presolveWork", budget.spent())
        put("integers", prepared.problem.numIntVars)
        put("booleans", prepared.problem.numBoolVars)
        put("reals", prepared.problem.numRealVars)
        put("sourceFactors", prepared.problem.factors.size)
        put("objectivePresent", prepared.objective != null)
        if (prepared.presolve?.infeasible == true || stop()) {
            put("outcome", if (stop()) "PRESOLVE_INTERRUPTED" else "PRESOLVE_REFUSED_ROOT")
            return@buildJsonObject
        }
        val allocations = (ManagementFactory.getThreadMXBean() as? ThreadMXBean)
            ?.takeIf { it.isThreadAllocatedMemoryEnabled }
        val before = allocations?.currentThreadAllocatedBytes
        val start = System.nanoTime()
        val relaxation = try {
            MpsLpAdmission.rootRelaxation(prepared.problem, prepared.objective, false, stop)
        } catch (failure: InvocationTargetException) {
            if (!stop()) throw failure.targetException
            put("outcome", "LAYOUT_INTERRUPTED")
            return@buildJsonObject
        }
        put("layoutNs", System.nanoTime() - start)
        val after = allocations?.currentThreadAllocatedBytes
        if (before != null && after != null && before >= 0L && after >= before) {
            put("layoutThreadAllocatedBytes", after - before)
        }
        put("outcome", "LAYOUT_READY")
        put("layout", MpsLpAdmission.shape(relaxation))
        put("estimate", sparseEstimate(relaxation, stop))
        prepared.objective?.let { objective ->
            val observed = Class.forName("com.eignex.klause.lp.bounding.SparseLpAdmissionKt")
                .methods.single { it.name == "observeSparsePreparation" }
                .invoke(null, prepared.problem, objective, stop) as Map<*, *>
            put("sparsePreparation", buildJsonObject {
                for ((key, value) in observed) put(key as String, value as Long)
            })
        }
    }

    private fun sparseEstimate(relaxation: Any, stop: ExecutionControl): JsonObject {
        val model = relaxation.javaClass.getMethod("getModel").invoke(relaxation)
        val estimate = Class.forName("com.eignex.klause.lp.bounding.SparseLpAdmissionKt")
            .methods.single { it.name == "estimateSparseLpAdmission" }
        val result = estimate.invoke(null, model, 0L, stop, true, Long.MAX_VALUE, true)
        val metrics = result.javaClass.getMethod("getMetrics").invoke(result) as Map<*, *>
        return buildJsonObject {
            for ((key, value) in metrics) put(key as String, value as Long)
        }
    }
}
