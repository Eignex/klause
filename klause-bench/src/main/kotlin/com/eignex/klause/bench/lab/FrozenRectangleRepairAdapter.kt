package com.eignex.klause.bench.lab

import com.eignex.klause.bench.report.Reports
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.selector.IndomainRandom
import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.SolveEvidence
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.runner.MiniZincRunner
import com.eignex.klause.ir.Factor
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.formats.flatzinc.FlatZincArray
import com.eignex.klause.formats.flatzinc.FlatZincProgram
import com.eignex.klause.formats.flatzinc.OznApplier
import com.eignex.klause.formats.flatzinc.SolveDirective
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FinitePipeline
import com.eignex.klause.solver.pipeline.FinitePipelineRequest
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.lab.bench.BenchArtifact
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchMetric
import com.eignex.lab.bench.BenchProtocol
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResources
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchSuite
import java.util.Base64
import java.util.zip.GZIPInputStream
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TimeSource
import kotlinx.serialization.Serializable
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put

fun main(args: Array<String>) {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(FrozenRectangleRepair, args, stdout = protocolOutput)
}

@Serializable
private data class Order(val axis: String, val before: Int, val after: Int, val gap: Long) {
    fun resolve(program: FlatZincProgram): Placement {
        require(axis == "x" || axis == "y")
        require(before > 0 && after > 0 && before != after && gap > 0)
        return Placement(
            program.intArray("c${axis}_max")[before - 1],
            program.intArray("c${axis}_min")[after - 1],
            gap,
        )
    }
}

@Serializable
private data class RepairChoice(val released: Order, val replacement: Order)

@Serializable
private data class GeometryPoint(val array: String, val index: Int) {
    fun resolve(program: FlatZincProgram): Int = program.intArray(array)[index - 1]
}

@Serializable
private data class GeometryEdge(val from: GeometryPoint, val to: GeometryPoint, val gap: Long) {
    fun resolve(program: FlatZincProgram): Placement = Placement(from.resolve(program), to.resolve(program), gap)
}

@Serializable
private data class GeometrySwitch(val before: GeometryEdge, val after: GeometryEdge)

private data class TrialScope(val held: List<Placement>, val released: List<Placement>)

private data class SpanCap(val variable: Int, val maximum: Long) {
    fun row() = Linear(longArrayOf(1L), intArrayOf(variable), LinearOp.LE, maximum)
    fun holds(sample: Sample): Boolean = sample.intValue(variable) <= maximum
}

private data class Placement(val end: Int, val origin: Int, val gap: Long) {
    fun holds(sample: Sample): Boolean = Math.subtractExact(sample.intValue(origin), sample.intValue(end)) >= gap
    fun row() = Linear(longArrayOf(1L, -1L), intArrayOf(end, origin), LinearOp.LE, -gap)
    fun complement() = Linear(longArrayOf(-1L, 1L), intArrayOf(end, origin), LinearOp.LE, gap - 1L)
}


private fun FlatZincProgram.intArray(name: String): IntArray {
    val array = arraysByName.getValue(name) as FlatZincArray.Vars
    require(array.elementKind == FlatZincArray.Vars.ElementKind.Int)
    return array.varIds
}

private object FrozenRectangleRepair : BenchSuite {
    override fun describe() = BenchDescriptor("frozen-rectangle-repair", "Paired seeded orientation repair")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val p = request.parameters
        val policy = p.getValue("policy")
        require(policy in setOf("reference-source", "check-center", "single-release", "adjacent-release", "screen-improve",
            "screen-target", "target-free", "target-held", "target-geometry"))
        if (policy == "target-geometry") {
            pinnedRectangles(p)
            pinnedFields(p)
            additionalPins(p)
            require(p.getValue("preparation-work").toLong() > 0)
        }
        p["geometry-switch"]?.let { encoded ->
            require(policy == "target-geometry")
            val choice = Reports.json.decodeFromString<GeometrySwitch>(encoded)
            require(choice.before.gap > 0 && choice.after.gap > 0)
        }
        p["geometry-holds"]?.let { encoded ->
            require(policy == "target-geometry")
            val holds = Reports.json.decodeFromString<List<GeometryEdge>>(encoded)
            require(holds.isNotEmpty() && holds.all { it.gap > 0 })
        }
        p["span-max"]?.let { maximum ->
            require(policy == "target-geometry" && maximum.toLong() >= 0)
            require(p.getValue("span-rectangle").toInt() > 0)
            require(p.getValue("span-axis") in setOf("width", "height"))
        }
        p["zero-origin-rectangle"]?.let { require(policy == "target-geometry" && it.toInt() > 0) }
        p["lb-tree-search"]?.toBooleanStrict()
        p["scoped-presolve"]?.toBooleanStrict()
        val reference = policy == "reference-source"
        p["exact-value-order"]?.let {
            require(policy.startsWith("target-") && it in setOf("random", "compact"))
        }
        val inputs = listOf("model", "data").map { role ->
            val identity = p.getValue("$role-sha")
            require(identity.matches(Regex("[0-9a-f]{64}")))
            BenchInput(p.getValue("$role-path"), BenchInputRoot.CORPUS, role, identity)
        }
        val wall = p.getValue("timeout-ms").toLong()
        require(wall > 0)
        if (!reference && policy != "check-center" && !policy.startsWith("screen-")) {
            require(p.getValue("work-per-trial").toLong() > 0)
        }
        val source = p.getValue("problem")
        val suite = if (reference) "mzn-bench" else "rectangle-repair"
        val referenceIdentity = if (reference) mapOf(
            "collection" to "mzn-challenge",
            "family" to source.substringBeforeLast('/'),
            "category" to "OPTIMIZATION",
            "sourcePlainSha256" to p.getValue("model-sha"),
            "sourceDataPlainSha256" to p.getValue("data-sha"),
            "budgetMs" to wall.toString(),
        ) else emptyMap()
        return p.getValue("seeds").split(',').map(String::toLong).distinct().map { seed ->
            val key = "$source/$seed/0"
            BenchCase(
                id = "$suite/$key",
                parameters = p - "seeds" + ("seed" to "$seed"),
                resources = BenchResources(cpus = 1, memoryMiB = 16_384, timeoutSeconds = wall / 1000 + 600L,
                    requiredTags = if (reference) emptySet() else LabSettings.runtimeTags()),
                inputs = inputs,
                attributes = mapOf(
                    "suite" to suite, "problem" to source, "seed" to "$seed",
                    "repeat" to "0", "pairKey" to key, "comparisonKey" to key,
                    "recordSchema" to if (reference) "solver-v1" else "rectangle-repair-v1", "format" to "MINIZINC",
                ) + referenceIdentity,
            )
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        require(case.parameters.getValue("policy") != "reference-source") {
            "Reference sources run through the lab reference backend"
        }
        LabInputs.verify(case, context)
        val p = case.parameters
        val out = context.outputDirectory.toFile().apply { mkdirs() }
        val sources = case.inputs.associate { it.role to LabInputs.path(it, context).toFile() }
        val hashes = sources.mapValues { (_, file) -> sha256(file.readBytes()) }
        val prep = TimeSource.Monotonic.markNow()
        val centerBytes = GZIPInputStream(Base64.getDecoder().decode(p.getValue("center")).inputStream()).use {
            it.readNBytes(128 * 1024 + 1)
        }
        require(centerBytes.size <= 128 * 1024 && sha256(centerBytes) == p.getValue("center-sha"))
        val sourceCenter = centerBytes.decodeToString(throwOnInvalidSequence = true)
        val starting = p.getValue("center-score").toLong()
        val checker by lazy {
            val compiler = requireNotNull(context.worktree).resolve(LabInputs.RUNTIME)
            RectEulerPointCheck(context, sources.getValue("model").toPath(), sources.getValue("data").toPath(), compiler)
        }
        if (p.getValue("policy") == "check-center") {
            val receipt = checker.point("center", sourceCenter, starting)
            return BenchResult(case.id, artifacts = context.artifacts("source-check"), details = receipt)
        }
        val ref = ProblemRef(
            p.getValue("problem"), Format.MINIZINC, ProblemSource.Prepared(sources.getValue("model")),
            Category.OPTIMIZATION, Expected.Unknown, data = ProblemSource.Prepared(sources.getValue("data")),
        )
        val runner = MiniZincRunner(timeoutSec = 300)
        val fzn = runner.compileFzn(ref)
        val raw = fzn.readBytes()
        val program = parseFlatZinc(raw.decodeToString())
        val render = OznApplier(runner.outputFile(fzn).readText())
        val original = program.problem.bake()
        val centerBudget = NodeBudget(1000L)
        val center = seedPoint(program, original, sourceCenter, centerBudget)
        val objective = requireNotNull(program.linearObjective())
        require(objective.evaluateLong(center) == starting)
        val geometry = p.getValue("policy") == "target-geometry"
        val retained = if (geometry) emptyList() else decodeOrders(program, p.getValue("retained"))
        require(retained.all { it.holds(center) })
        require(holds(original, center, ExecutionControl.Never)) { "Center does not satisfy the compiled original" }
        val geometryPins = if (geometry) {
            val fields = pinnedFields(p)
            val rectangles = pinnedRectangles(p)
            val common = rectangles.flatMap { rectangle ->
                fields.map { name ->
                    val key = if (rectangles.size == 1) name else "$name[$rectangle]"
                    key to program.intArray(name)[rectangle - 1]
                }
            }
            val extra = additionalPins(p).map { (name, rectangle) ->
                "$name[$rectangle]" to program.intArray(name)[rectangle - 1]
            }
            (common + extra).toMap()
        } else emptyMap()
        val spanCap = p["span-max"]?.let { maximum ->
            val variable = program.intArray("c_${p.getValue("span-axis")}")[p.getValue("span-rectangle").toInt() - 1]
            SpanCap(variable, maximum.toLong())
        }
        val zeroOriginRectangle = p["zero-origin-rectangle"]?.toInt()
        val zeroOrigins = zeroOriginRectangle?.let { rectangle ->
            listOf(program.intArray("cx_min")[rectangle - 1], program.intArray("cy_min")[rectangle - 1])
        }.orEmpty()
        val pinRows = geometryPins.values.distinct().map { id ->
            Linear(longArrayOf(1L), intArrayOf(id), LinearOp.EQ, center.intValue(id))
        } + zeroOrigins.map { id -> Linear(longArrayOf(1L), intArrayOf(id), LinearOp.EQ, 0L) }
        val preparationMs = prep.elapsedNow().inWholeMilliseconds
        val centerReceipt = if (geometry) checker.point("center", sourceCenter, starting) else null
        check(centerReceipt == null || centerReceipt["state"]?.jsonPrimitive?.content == "valid")
        val guard = ExecutionControl.after(p.getValue("timeout-ms").toLong().milliseconds)
        val timer = TimeSource.Monotonic.markNow()
        val seed = p.getValue("seed").toLong()
        val exactValueOrder = p["exact-value-order"]
        val scopedPresolve = p["scoped-presolve"]?.toBooleanStrict() ?: true
        if (p.getValue("policy").startsWith("screen-")) {
            val cutoff = if (p.getValue("policy") == "screen-target") p.getValue("target-score").toLong()
            else Math.subtractExact(starting, 1L)
            require(cutoff < starting)
            val depth = p.getValue("release-depth").toInt()
            require(depth in 0..retained.size)
            val screened = screenReleases(program, objective, retained, cutoff, depth, seed, guard)
            return BenchResult(case.id, details = buildJsonObject {
                put("policy", p.getValue("policy"))
                put("sourceModelSha256", hashes.getValue("model"))
                put("sourceDataSha256", hashes.getValue("data"))
                put("compiledContentSha256", SolveEvidence.flatZincContentHash(fzn))
                put("centerSha256", sha256(centerBytes))
                put("centerScore", starting)
                put("centerCompletionWork", centerBudget.spent)
                put("cutoff", cutoff)
                put("releaseDepth", depth)
                put("preparationMs", preparationMs)
                put("elapsedMs", timer.elapsedNow().inWholeMilliseconds)
                put("wallLimitReached", guard())
                put("testedScopes", JsonArray(screened))
            })
        }
        val target = p.getValue("policy").takeIf { it.startsWith("target-") }?.let { p.getValue("target-score").toLong() }
        require(target == null || target < starting)
        val trials = if (target != null) {
            val held = if (p.getValue("policy") == "target-held") retained else emptyList()
            val geometryHolds = p["geometry-holds"]?.let { encoded ->
                Reports.json.decodeFromString<List<GeometryEdge>>(encoded).map { it.resolve(program) }.distinct()
            }.orEmpty()
            require(geometryHolds.all { it.holds(center) })
            val geometrySwitch = p["geometry-switch"]?.let { encoded ->
                Reports.json.decodeFromString<GeometrySwitch>(encoded)
            }
            if (geometrySwitch == null) {
                listOf(TrialScope(held + geometryHolds, emptyList()))
            } else {
                val before = geometrySwitch.before.resolve(program)
                val after = geometrySwitch.after.resolve(program)
                require(before.holds(center) && !after.holds(center))
                listOf(TrialScope(held + geometryHolds + after, listOf(before)))
            }
        } else {
            repairScopes(program, p, retained, center)
        }
        val cap = p.getValue("work-per-trial").toLong()
        val objectiveId = program.intVarsByName.getValue((program.solve as SolveDirective.Minimize).objVar)
        fun scoreRow(cutoff: Long) = Linear(longArrayOf(1L), intArrayOf(objectiveId), LinearOp.LE, cutoff)
        val artifacts = ArrayList<BenchArtifact>()
        val reports = ArrayList<kotlinx.serialization.json.JsonObject>()
        val improved = ArrayList<Pair<String, Long>>()
        var best = starting
        var spent = 0L

        fun offer(sample: Sample?, scope: List<Placement>, released: List<Placement>, name: String) {
            if (sample == null) return
            val score = objective.evaluateLong(sample)
            if (score >= best) return
            check(target == null || score <= target)
            check(scope.all { it.holds(sample) } && released.none { it.holds(sample) })
            check(geometryPins.values.all { sample.intValue(it) == center.intValue(it) })
            check(zeroOrigins.all { sample.intValue(it) == 0L })
            check(spanCap?.holds(sample) != false)
            check(holds(original, sample, ExecutionControl.Never)) { "Improvement violates the compiled original" }
            val path = "$name-$score.dzn"
            out.resolve(path).writeText(render.render(program, sample))
            artifacts.add(BenchArtifact(path, description = "Scoped native witness for original-source checking"))
            improved.add(path to score)
            best = score
        }

        for ((index, trialScope) in trials.withIndex()) {
            if (guard()) break
            val (scope, released) = trialScope
            val trial = TimeSource.Monotonic.markNow()
            val scoped = program.problem.addRows(
                scope.map(Placement::row) + released.map(Placement::complement) +
                    pinRows + listOfNotNull(target?.let(::scoreRow), spanCap?.row()),
            )
            val limit = NodeBudget(cap)
            val descent = if (geometry) null else LocalSearchSolver(
                scoped.bake(guard),
                definitionalSweep = DefinitionalSweep.fromSource(scoped, program.definitionHints, guard),
                perMoveInvariants = true,
            ).minimize(objective, LocalSearchParams(
                maxFlips = p.getValue("seeded-moves").toLong(), nodeBudget = limit,
                randomSeed = seed + index, cancellation = guard, initialAssignment = center,
            ))
            offer(descent?.assignment, scope, released, "trial-$index-seeded")
            val descentWork = limit.spent
            val prepare = TimeSource.Monotonic.markNow()
            val cutoff = minOf(Math.subtractExact(best, 1L), target ?: Long.MAX_VALUE)
            val presolveBudget = if (geometry) PresolveBudget(p.getValue("preparation-work").toLong()) else null
            val capped = if (target == cutoff) scoped else scoped.addRows(listOf(scoreRow(cutoff)))
            val hasBudget = !guard() && !limit.exhausted()
            val prepared = if (hasBudget && scopedPresolve) {
                FinitePipeline.prepare(FinitePipelineRequest(
                    capped, FiniteEngine.BACKTRACK, objective,
                    cancellation = guard, presolveBudget = presolveBudget, randomSeed = seed + index,
                ))
            } else null
            val preparation = prepare.elapsedNow().inWholeMilliseconds
            val presolveInfeasible = prepared?.presolve?.infeasible == true
            val result = if (!hasBudget || presolveInfeasible || guard()) null else {
                val base = BacktrackCatalog.byLabel("lp-lbtree").build(seed + index, null)
                val recipe = p["lb-tree-search"]?.let { value ->
                    base.copy(lpPlan = base.lpPlan.copy(lbTreeSearch = value.toBooleanStrict()))
                } ?: base
                val valueSelector = when (exactValueOrder) {
                    "random" -> IndomainRandom
                    "compact" -> BacktrackCatalog.byLabel("satOptimized").build(seed + index, null).valueSelector
                    else -> recipe.valueSelector
                }
                val searchObjective = if (prepared == null) objective else requireNotNull(prepared.objective)
                BacktrackSolver((prepared?.problem ?: capped).bake(guard)).minimize(
                    searchObjective,
                    recipe.copy(nodeBudget = limit, cancellation = guard, valueSelector = valueSelector),
                )
            }
            val sample = result?.assignment?.let { if (prepared == null) it else prepared.reconstruct(it) }
            offer(sample, scope, released, "trial-$index-complete")
            spent += limit.spent
            reports.add(buildJsonObject {
                put("trial", index)
                put("scopeSize", scope.size + released.size)
                put("releasedOrders", released.size)
                put("seed", seed + index)
                put("work", limit.spent)
                put("seededWork", descentWork)
                put("seededVerdict", descent?.verdict() ?: "not-run")
                put("completeVerdict", if (presolveInfeasible) "scoped-presolve-infeasible" else result?.verdict() ?: "skipped")
                put("completeCutoff", cutoff)
                (result as? MinimizeResult.Optimal)?.gapBound?.let { put("completeGapBound", it) }
                result?.stats?.search?.nodes?.sum?.let { put("completeSearchNodes", it) }
                result?.stats?.search?.propagationWork?.sum?.let { put("completePropagationWork", it) }
                result?.stats?.lp?.let { lp ->
                    put("nodeLpPasses", lp.nodePasses.sum)
                    put("standaloneLpPasses", lp.standalonePasses.sum)
                    put("rootLpPasses", lp.rootPasses.sum)
                }
                presolveBudget?.let { put("preparationWork", it.spent()) }
                put("preparationMs", preparation)
                put("elapsedMs", trial.elapsedNow().inWholeMilliseconds)
                put("bestObserved", best)
            })
        }
        val elapsed = timer.elapsedNow().inWholeMilliseconds
        val timedOut = guard()
        var sourceCheckedBest = starting
        val checked = improved.map { (path, score) ->
            val receipt = checker.point(path.removeSuffix(".dzn"), out.resolve(path).readText(), score)
            if (receipt["state"]?.jsonPrimitive?.content == "valid") sourceCheckedBest = minOf(sourceCheckedBest, score)
            buildJsonObject { put("path", path); put("receipt", receipt) }
        }
        return BenchResult(
            caseId = case.id,
            metrics = listOf(BenchMetric("searchWork", spent.toDouble(), "decision-equivalents")),
            artifacts = artifacts + context.artifacts("source-check"),
            details = buildJsonObject {
                put("policy", p.getValue("policy"))
                exactValueOrder?.let { put("exactValueOrder", it) }
                put("sourceModelSha256", hashes.getValue("model"))
                put("sourceDataSha256", hashes.getValue("data"))
                put("compiledSha256", sha256(raw))
                put("compiledContentSha256", SolveEvidence.flatZincContentHash(fzn))
                put("centerSha256", sha256(centerBytes))
                put("centerScore", starting)
                put("centerCompletionWork", centerBudget.spent)
                if (centerReceipt != null) {
                    put("centerCheck", centerReceipt)
                    val rectangles = pinnedRectangles(p)
                    if (rectangles.size == 1) put("pinRectangle", rectangles.single())
                    put("pinRectangles", JsonArray(rectangles.map(::JsonPrimitive)))
                    put("geometryPins", buildJsonObject {
                        geometryPins.forEach { (field, id) -> put(field, center.intValue(id)) }
                    })
                }
                if (spanCap != null) put("spanCap", buildJsonObject {
                    put("axis", p.getValue("span-axis"))
                    put("rectangle", p.getValue("span-rectangle").toInt())
                    put("maximum", spanCap.maximum)
                })
                zeroOriginRectangle?.let { put("zeroOriginRectangle", it) }
                p["lb-tree-search"]?.let { put("lbTreeSearch", it.toBooleanStrict()) }
                p["scoped-presolve"]?.let { put("scopedPresolve", scopedPresolve) }
                p["geometry-switch"]?.let { put("geometrySwitch", Reports.json.parseToJsonElement(it)) }
                p["geometry-holds"]?.let { put("geometryHoldsSha256", sha256(it.toByteArray())) }
                put("observedBestScore", best)
                put("independentlyCheckedBestScore", sourceCheckedBest)
                if (target != null) {
                    put("targetScore", target)
                    put("checkedTargetReached", sourceCheckedBest <= target)
                }
                put("preparationMs", preparationMs)
                put("elapsedMs", elapsed)
                put("wallLimitMs", p.getValue("timeout-ms").toLong())
                put("wallLimitReached", timedOut)
                put("completedTrials", reports.size)
                put("searchWork", spent)
                put("trials", JsonArray(reports))
                put("witnessChecks", JsonArray(checked))
            },
        )
    }
}

private fun pinnedRectangles(parameters: Map<String, String>): List<Int> =
    parameters.getValue("pin-rectangle").split(',').map(String::toInt).distinct().also { rectangles ->
        require(rectangles.all { it > 0 })
    }

private val RECTANGLE_SIZES = listOf("c_width", "c_height")
private val RECTANGLE_FIELDS = RECTANGLE_SIZES + listOf("cx_min", "cy_min")

private fun pinnedFields(parameters: Map<String, String>): List<String> {
    val fields = parameters["pin-fields"]?.split(',')?.distinct()
        ?: if (parameters.getValue("pin-origins").toBooleanStrict()) RECTANGLE_FIELDS else RECTANGLE_SIZES
    require(fields.all { it in RECTANGLE_FIELDS })
    return fields
}

private fun additionalPins(parameters: Map<String, String>): List<Pair<String, Int>> =
    parameters["additional-geometry-pins"]?.split(',')?.map { pin ->
        val parts = pin.split(':', limit = 2)
        require(parts.size == 2 && parts[0] in RECTANGLE_FIELDS)
        val rectangle = parts[1].toInt()
        require(rectangle > 0)
        parts[0] to rectangle
    }?.distinct().orEmpty()

private fun repairScopes(
    program: FlatZincProgram,
    parameters: Map<String, String>,
    retained: List<Placement>,
    center: Sample,
): List<TrialScope> {
    val primary = decodeChoices(program, parameters.getValue("choices"))
    val adjacent = decodeChoices(program, parameters.getValue("adjacent-choices"))
    require(primary.size == adjacent.size)
    require(primary.zip(adjacent).all { (first, second) -> first.first != second.first })
    require((primary + adjacent).all { (released, added) -> released in retained && !added.holds(center) })
    val paired = parameters.getValue("policy") == "adjacent-release"
    return primary.mapIndexed { index, choice ->
        val selected = if (paired) listOf(choice, adjacent[index]) else listOf(choice)
        val released = selected.map { it.first }
        TrialScope(retained.filter { it !in released } + selected.map { it.second }, released)
    }
}

private fun screenReleases(
    program: FlatZincProgram,
    objective: LinearObjective,
    retained: List<Placement>,
    cutoff: Long,
    maxReleaseDepth: Int,
    seed: Long,
    guard: ExecutionControl,
): List<JsonObject> {
    val objectiveId = program.intVarsByName.getValue((program.solve as SolveDirective.Minimize).objVar)
    val strict = Linear(longArrayOf(1L), intArrayOf(objectiveId), LinearOp.LE, cutoff)
    val out = ArrayList<JsonObject>()
    for (depth in 0..maxReleaseDepth) for (released in subsets(retained.size, depth)) {
        if (guard()) return out
        val nativeRows = retained.mapIndexed { index, placement ->
            if (index in released) placement.complement() else placement.row()
        }
        val started = TimeSource.Monotonic.markNow()
        val scoped = program.problem.addRows(nativeRows + strict)
        val root = scoped.bake(guard).baked
        if (guard()) return out
        val status = if (root is PropagationResult.Unsat) "native-root-refuted" else {
            val prepared = FinitePipeline.prepare(FinitePipelineRequest(
                scoped, FiniteEngine.BACKTRACK, objective, cancellation = guard, randomSeed = seed,
            ))
            if (guard()) return out
            val refutedAtPreparedRoot = (prepared.problem as? BakedProblem)?.baked is PropagationResult.Unsat
            if (prepared.presolve?.infeasible == true || refutedAtPreparedRoot) "native-presolve-refuted" else "open"
        }
        out.add(buildJsonObject {
            put("released", JsonArray(released.map(::JsonPrimitive)))
            put("status", status)
            put("elapsedMs", started.elapsedNow().inWholeMilliseconds)
        })
    }
    return out
}

private fun subsets(size: Int, count: Int): Sequence<IntArray> = sequence {
    val indices = IntArray(count) { it }
    while (true) {
        yield(indices.copyOf())
        var index = count - 1
        while (index >= 0 && indices[index] == size - count + index) index--
        if (index < 0) break
        indices[index]++
        for (next in index + 1 until count) indices[next] = indices[next - 1] + 1
    }
}

private fun decodeOrders(program: FlatZincProgram, input: String): List<Placement> =
    BenchProtocol.json.decodeFromString<List<Order>>(input).map { it.resolve(program) }.also {
        require(it.isNotEmpty() && it.distinct().size == it.size)
    }

private fun decodeChoices(program: FlatZincProgram, input: String): List<Pair<Placement, Placement>> =
    BenchProtocol.json.decodeFromString<List<RepairChoice>>(input)
        .map { it.released.resolve(program) to it.replacement.resolve(program) }
        .also { require(it.isNotEmpty() && it.distinct().size == it.size) }

private fun seedPoint(program: FlatZincProgram, original: BakedProblem, dzn: String, budget: NodeBudget): Sample {
    require(original.numRealVars == 0)
    val pins = LinkedHashMap<Int, Long>()
    for (name in listOf("x", "y", "cx_min", "cy_min", "cx_max", "cy_max")) {
        val values = Regex("^$name = \\[(.*)];$", RegexOption.MULTILINE).findAll(dzn).single()
            .groupValues[1].split(',').map { it.trim().toLong() }
        val ids = program.intArray(name)
        require(ids.size == values.size)
        for ((index, id) in ids.withIndex()) {
            val value = values[index]
            require(pins.put(id, value)?.let { it == value } ?: true)
        }
    }
    val stop = ExecutionControl.after(30.seconds)
    val result = BacktrackSolver(original).solve(BacktrackParams(
        assumptions = Assumptions(ints = pins), nodeBudget = budget, cancellation = stop, randomSeed = 1L,
    ))
    require(result is SolveResult.Sat) { "Unable to complete the checked imported geometry: ${result::class.simpleName}" }
    val center = result.assignment
    require(pins.all { (id, value) -> center.intValue(id) == value })
    return center
}

private fun holds(problem: BakedProblem, sample: Sample, stop: ExecutionControl): Boolean {
    val pins = Assumptions(
        bools = (0 until sample.numBoolVars).associateWith(sample::boolValue),
        ints = (0 until sample.numIntVars).associateWith(sample::intValue),
    )
    return PropagationSession(problem, stop, nativeSat = true).seed(pins) is PropagationResult.Implied
}

private fun Problem.addRows(rows: List<Factor>): Problem =
    if (rows.isEmpty()) this else withFactors(factors.toList() + rows,
        impliedFactorMask?.copyOf(factors.size + rows.size))

private fun MinimizeResult.verdict(): String = when (this) {
    is MinimizeResult.Infeasible -> "scoped-infeasible"
    is MinimizeResult.Optimal -> "scoped-optimal"
    is MinimizeResult.BestFound -> "best-found"
    else -> "unknown"
}
