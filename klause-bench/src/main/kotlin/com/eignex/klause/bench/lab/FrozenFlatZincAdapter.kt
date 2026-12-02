package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.SolveRecord
import com.eignex.klause.bench.metric.SolverInvocation
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.runner.Budget
import com.eignex.klause.bench.runner.MiniZincRunner
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchStatus
import com.eignex.lab.bench.BenchSuite
import kotlinx.serialization.json.jsonObject
import java.util.Base64
import java.util.zip.GZIPInputStream
import java.time.Instant

fun main(args: Array<String>) {
    configureLabPaths()
    BenchCli.execute(FrozenFlatZincSuite, args)
}

/** Replays an already compiled model through the installed CLI without a staged compiler. */
internal object FrozenFlatZincSuite : BenchSuite {
    private const val MAX_MODEL_BYTES = 1_048_576
    private val sourceKeys = setOf("source-name", "flatzinc-sha256", "flatzinc-gzip-base64")

    override fun describe() = BenchDescriptor("frozen-flatzinc", "Installed CLI replay of captured FlatZinc")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val source = request.parameters.filterKeys { it in sourceKeys }
        require(source.keys == sourceKeys)
        val name = source.getValue("source-name")
        require(name.matches(Regex("[a-zA-Z0-9][a-zA-Z0-9_-]{0,80}")))
        val hash = source.getValue("flatzinc-sha256")
        require(hash.matches(Regex("[a-f0-9]{64}")))
        require(source.getValue("flatzinc-gzip-base64").length in 1..96_000)
        val settings = LabSettings(request.parameters - sourceKeys)
        require(settings.measurement == "none")
        return settings.engines.flatMap { engine ->
            settings.seeds.map { seed ->
                val key = "frozen-flatzinc/$name/$engine/$seed"
                BenchCase(
                    key, settings.caseParameters(engine, seed) + source, settings.resources(compilerStaged = false),
                    attributes = mapOf("suite" to "frozen-flatzinc", "problem" to name, "format" to "FLATZINC",
                        "category" to "OPTIMIZATION", "pairKey" to key, "comparisonKey" to key, "seed" to seed.toString(),
                        "recordSchema" to "solver-v1", "sourcePlainSha256" to hash),
                )
            }
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val p = case.parameters
        val gzip = Base64.getDecoder().decode(p.getValue("flatzinc-gzip-base64"))
        val source = GZIPInputStream(gzip.inputStream()).use { it.readNBytes(MAX_MODEL_BYTES + 1) }
        val hash = sha256(source)
        require(source.size in 1..MAX_MODEL_BYTES && hash == p.getValue("flatzinc-sha256"))
        val report = context.outputDirectory.resolve("report").toFile().apply { mkdirs() }
        val file = report.resolve("model.fzn").apply { writeBytes(source) }
        val name = p.getValue("source-name")
        val ref = ProblemRef(name, Format.MINIZINC, ProblemSource.Prepared(file), Category.OPTIMIZATION, Expected.Unknown)
        val entry = MiniZincRunner().resolveCompiled(ref, file)
        val settings = SolverInvocation.Settings(
            engine = p.getValue("engine").takeUnless { it == "default" },
            processors = case.resources.cpus, seed = p.getValue("seed").toLong(), lp = p["lp"],
            presolve = p["presolve"], exact = p["exact"]?.toBooleanStrict() ?: false,
            completeAssignment = p.getValue("complete-assignment").toBooleanStrict(),
            verbose = p["verbose"]?.toBooleanStrict(),
            params = p.filterKeys { it.startsWith("param.") }.map { (key, value) -> "${key.removePrefix("param.")}=$value" },
        )
        val budget = Budget(p.getValue("timeout-ms").toLong())
        val environment = LabRuntime.environment(case, context)
        val command = SolverInvocation.klauseCommand(entry, settings, budget, optimize = entry.optimizes, file = file)
        val result = SolverInvocation.invoke(command, SolverInvocation.Dialect.MINIZINC,
            hardTimeoutMs = budget.timeoutMillis * 2 + 20_000, captureDirectory = report, startProcess = { argv ->
                ProcessBuilder(argv).directory(requireNotNull(context.worktree).toFile()).apply {
                    environment().putAll(environment)
                }.start()
            })
        val record = SolveRecord(
            name, "klause", settings.engine, case.resources.cpus, settings.seed, budget.timeoutMillis,
            if (entry.optimizes) "optimize" else "satisfy", entry.maximize, result.feasible, result.objective,
            result.timeToBestMs, result.timeToFirstFeasibleMs, result.proven, result.stats,
            gitSha = Reports.readGitSha(), timestamp = Instant.now().toString(), command = result.command,
            sourceHashes = mapOf("model" to hash), elapsedMs = result.elapsedMs, exactObjective = result.exactObjective,
        )
        val details = Reports.json.encodeToJsonElement(SolveRecord.serializer(), record).jsonObject
        return BenchResult(case.id, BenchStatus.SUCCESS, artifacts = context.artifacts("report"), details = details)
    }
}
