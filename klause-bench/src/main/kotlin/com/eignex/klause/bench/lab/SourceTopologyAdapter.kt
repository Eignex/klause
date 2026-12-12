package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.profile.MpsLpAdmission
import com.eignex.klause.bench.profile.MpsPackedComponentCensus
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsModel
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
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
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.json.buildJsonArray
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
        require(request.parameters.keys.all { it in setOf("cases", "preparation", "solve", "seeds") })
        val preparation = request.parameters["preparation"] ?: "none"
        require(preparation in setOf("none", "exact", "numerical"))
        val solve = request.parameters["solve"] ?: "none"
        require(solve in setOf("none", "ordinary", "split") && (solve == "none" || preparation == "exact"))
        val seeds = request.parameters["seeds"]?.split(',')?.map(String::toLong) ?: listOf(3L)
        require(seeds.isNotEmpty() && seeds.distinct().size == seeds.size && (solve != "none" || seeds.size == 1))
        val cases = BenchProtocol.json.decodeFromString<List<BenchCase>>(request.parameters.getValue("cases"))
        require(cases.isNotEmpty() && cases.map { it.id }.distinct().size == cases.size)
        return cases.flatMap { case ->
            val input = case.inputs.single()
            require(input.root == BenchInputRoot.CORPUS && input.role == "model")
            require(input.sha256?.matches(Regex("[a-f0-9]{64}")) == true)
            require(case.attributes.getValue("problem").isNotBlank())
            seeds.map { seed ->
                case.copy(id = if (solve == "none") case.id else "${case.id}/$seed",
                    parameters = mapOf("preparation" to preparation, "solve" to solve, "seed" to seed.toString()),
                    resources = BenchResources(1, 2048, 120),
                    attributes = case.attributes + mapOf("recordSchema" to "source-topology-v1", "seed" to "$seed"))
            }
        }
    }

    @Suppress("TooGenericExceptionCaught") // Keep independent parser refusals in the census.
    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val report = context.outputDirectory.resolve("source-topology.json")
        val input = case.inputs.single()
        val packed = requireNotNull(input.sha256)
        val name = case.attributes.getValue("problem")
        val preparation = case.parameters.getValue("preparation")
        val solve = case.parameters.getValue("solve")
        val seed = case.parameters.getValue("seed").toLong()
        val overrides = if (preparation == "exact") {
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
                put("prepared", preparedShape(parsed, preparation == "numerical", solve, seed))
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

    private fun preparedShape(parsed: MpsModel, numerical: Boolean, solve: String, seed: Long) = buildJsonObject {
        val stop = ExecutionControl.after(20.seconds)
        val source = parsed.toLinearSourceProblem(cancellation = stop)
        put("revision", Reports.readGitSha())
        put("numerical", numerical)
        put("searchRequested", solve != "none")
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
            randomSeed = seed, preparedPlan = plan, numericalLp = numerical,
        ))
        put("work", budget.spent())
        put("allowance", budget.allowance)
        put("status", when {
            preparation.presolve?.infeasible == true -> "refuted"
            stop() -> "preparation-interrupted"
            else -> "prepared"
        })
        if (preparation.presolve?.infeasible != true && !stop()) {
            val problem = preparation.problem as? BakedProblem
            if (problem != null) put("declaredFactorSupport", finiteSupport(problem, stop))
            put("root", MpsLpAdmission.shape(preparation.problem, preparation.objective, false, stop))
            val objective = preparation.objective
            if (solve != "none" && problem != null && objective != null && problem.numBoolVars == 0 &&
                problem.numRealVars == 0 && source.variables.all { it.integer } &&
                (0 until problem.numIntVars).all { problem.intBounds.hasLower(it) && problem.intBounds.hasUpper(it) }
            ) {
                put("searchExecuted", true)
                val count = source.variables.size
                put("solve", PreparedFiniteBlockSolve.measure(problem, objective, ExecutionControl.after(20.seconds),
                    seed, split = solve == "split") { sample, token ->
                    token.charge(count.toLong() + sample.numIntVars)
                    if (token()) return@measure null
                    val restored = preparation.reconstruct(sample)
                    val values = List(count) { index ->
                        BigFraction.ofLong(restored.intValue(plan.integerCoordinate(index)))
                    }
                    source.checkMpsWitness(values, token)?.objective?.toString()
                })
            }
        }
    }

    private fun finiteSupport(problem: BakedProblem, stop: ExecutionControl) = buildJsonObject {
        val deductions = problem.baked as? PropagationResult.Implied ?: return@buildJsonObject
        val intOffset = problem.numBoolVars
        val realOffset = intOffset + problem.numIntVars
        val columns = realOffset + problem.numRealVars
        val fixed = BooleanArray(columns)
        for (variable in deductions.boolKeys) fixed[variable] = true
        for (variable in 0 until problem.numIntVars) {
            fixed[intOffset + variable] = problem.rootIntDomain(variable).isFixed &&
                problem.intBounds.hasLower(variable) && problem.intBounds.hasUpper(variable)
        }
        val connected = IntDisjointSet(columns)
        val factorAnchor = IntArray(problem.numFactors) { -1 }
        for ((index, factor) in problem.factors.withIndex()) {
            if (stop()) return@buildJsonObject
            val variables = factor.variables
            fun attach(column: Int) {
                if (fixed[column]) return
                val anchor = factorAnchor[index]
                if (anchor < 0) factorAnchor[index] = column else connected.union(anchor, column)
            }
            for (variable in factor.boolVars) attach(variable)
            for (variable in variables.ints) attach(intOffset + variable)
            for (variable in variables.reals) attach(realOffset + variable)
        }
        val sizes = Array(columns) { IntArray(4) }
        var fixedOnlyFactors = 0
        for (anchor in factorAnchor) {
            if (anchor < 0) fixedOnlyFactors++ else sizes[connected.find(anchor)][0]++
        }
        for (column in fixed.indices) {
            if (stop()) return@buildJsonObject
            if (fixed[column]) continue
            val namespace = when {
                column < intOffset -> 1
                column < realOffset -> 2
                else -> 3
            }
            sizes[connected.find(column)][namespace]++
        }
        put("fixedOnlyFactors", fixedOnlyFactors)
        put("isolatedColumns", sizes.filter { it[0] == 0 }.sumOf { it[1] + it[2] + it[3] })
        put("components", buildJsonArray {
            for (size in sizes.filter { it[0] > 0 }.sortedByDescending { it[0] }) {
                add(buildJsonObject {
                    put("factors", size[0])
                    put("bools", size[1])
                    put("ints", size[2])
                    put("reals", size[3])
                })
            }
        })
    }
}
