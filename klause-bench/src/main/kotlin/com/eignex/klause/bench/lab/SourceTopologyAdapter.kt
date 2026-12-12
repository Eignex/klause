package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.profile.MpsLpAdmission
import com.eignex.klause.bench.profile.MpsPackedComponentCensus
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsModel
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FinitePipeline
import com.eignex.klause.solver.pipeline.FinitePipelineRequest
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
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
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.nio.file.Files
import kotlin.time.Duration.Companion.seconds

fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(SourceTopologySuite, args, stdout = protocolOutput)
}

internal object SourceTopologySuite : BenchSuite {
    override fun describe() = BenchDescriptor("source-topology", "MPS row connectivity from verified input bytes")

    override fun plan(request: BenchRequest): List<BenchCase> {
        require(request.parameters.keys.all { it in setOf("cases", "preparation") })
        val preparation = request.parameters["preparation"] ?: "none"
        require(preparation in setOf("none", "exact", "numerical", "exact-optima"))
        val cases = BenchProtocol.json.decodeFromString<List<BenchCase>>(request.parameters.getValue("cases"))
        require(cases.isNotEmpty() && cases.map { it.id }.distinct().size == cases.size)
        return cases.map { case ->
            val input = case.inputs.single()
            require(input.root == BenchInputRoot.CORPUS && input.role == "model")
            require(input.sha256?.matches(Regex("[a-f0-9]{64}")) == true)
            require(case.attributes.getValue("problem").isNotBlank())
            case.copy(parameters = mapOf("preparation" to preparation), resources = BenchResources(1, 2048, 120),
                attributes = case.attributes + ("recordSchema" to "source-topology-v1"))
        }
    }

    @Suppress("TooGenericExceptionCaught") // Keep independent parser refusals in the census.
    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val report = context.outputDirectory.resolve("source-topology.json")
        val input = case.inputs.single()
        val packed = requireNotNull(input.sha256)
        val name = case.attributes.getValue("problem")
        val preparation = case.parameters.getValue("preparation")
        val overrides = if (preparation == "exact" || preparation == "exact-optima") {
            SemanticOverrides(feasibilityTolerance = SourceTolerance(), optimalityTolerance = OptimalityTolerance())
        } else SemanticOverrides()
        LabInputs.verify(case, context, cacheDirectory = null)
        val bytes = CorpusFiles.open(LabInputs.path(input, context).toFile()).use { it.readNBytes(16 * 1024 * 1024 + 1) }
        val plain = sha256(bytes)
        val details = try {
            require(bytes.size <= 16 * 1024 * 1024)
            val parsed = Mps.parse(bytes.decodeToString(), overrides)
            val raw = MpsPackedComponentCensus.shape(parsed, name, packed, plain)
            if (preparation == "none") raw else buildJsonObject {
                raw.forEach { (key, value) -> put(key, value) }
                put("prepared", preparedShape(parsed, numerical = preparation == "numerical",
                    integralOptima = preparation == "exact-optima"))
            }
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

    private fun preparedShape(parsed: MpsModel, numerical: Boolean, integralOptima: Boolean) = buildJsonObject {
        val stop = ExecutionControl.after(20.seconds)
        val source = parsed.toLinearSourceProblem(cancellation = stop)
        put("revision", Reports.readGitSha())
        put("numerical", numerical)
        put("searchExecuted", false)
        if (source == null) {
            put("status", "capture-interrupted")
            return@buildJsonObject
        }
        check(source.semantics.relaxesFeasibility == numerical)
        val budget = PresolveBudget(1_650_000_000L)
        val operation = if (source.objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()), operation, FiniteEngine.BACKTRACK,
            maximize = source.objective?.sense == ObjectiveSense.MAXIMIZE, cancellation = stop,
            boundCancellation = budget.slice(budget.allowance / 2L) or stop,
        ))
        put("route", invocation.route::class.simpleName)
        val plan = invocation.preparedPlan
        val canonical = plan?.model
        if (plan == null || canonical == null || stop()) {
            put("status", "no-finite-plan")
            return@buildJsonObject
        }
        val preparation = FinitePipeline.prepare(FinitePipelineRequest(
            canonical, FiniteEngine.BACKTRACK, MpsLpAdmission.preparedObjective(plan),
            cancellation = stop, solveCancellation = stop, presolveBudget = budget,
            randomSeed = 3L, preparedPlan = plan, numericalLp = numerical,
        ))
        put("work", budget.spent())
        put("allowance", budget.allowance)
        put("status", when {
            preparation.presolve?.infeasible == true -> "refuted"
            stop() -> "preparation-interrupted"
            else -> "prepared"
        })
        if (preparation.presolve?.infeasible != true && !stop()) {
            val relaxation = MpsLpAdmission.rootRelaxation(preparation.problem, preparation.objective, false, stop)
            put("root", MpsLpAdmission.shape(relaxation))
            check(!integralOptima || !numerical)
            val finite = preparation.problem as? BakedProblem
            if (integralOptima && finite != null && finite.numRealVars == 0 && !stop()) {
                val model = relaxation.javaClass.getMethod("getModel").invoke(relaxation)
                val variables = relaxation.javaClass.getMethod("getColVarId").invoke(relaxation) as IntArray
                val booleans = relaxation.javaClass.getMethod("getColIsBool").invoke(relaxation) as BooleanArray
                val run = Class.forName("com.eignex.klause.lp.engine.IntegralComponentOptimumScreenKt")
                    .methods.single { it.name.startsWith("screenIntegralComponentOptima") }
                val before = budget.spent()
                val grant = minOf(budget.remaining() / 8L, 32_000_000L)
                val token = budget.slice(grant) or stop
                val scope = PreparedBlockWitness(finite, variables, booleans, token)
                val counts = run.invoke(null, model, token, scope::check) as LongArray
                put("integralOptima", buildJsonObject {
                    put("workOffered", grant)
                    put("workUsed", budget.spent() - before)
                    put("components", counts[0])
                    put("floatComplete", counts[1])
                    put("certifiedOptima", counts[2])
                    put("integralOptima", counts[3])
                    put("integralOptimaColumns", counts[4])
                    put("preparedScopeChecked", counts[5])
                    put("unfixedPreparedCoordinates", counts[6])
                })
            }
        }
    }
}
