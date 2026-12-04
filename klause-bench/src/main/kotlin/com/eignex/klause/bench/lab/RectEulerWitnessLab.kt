package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.report.Reports
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchStatus
import com.eignex.lab.bench.BenchSuite
import kotlinx.serialization.encodeToString
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put
import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.TimeUnit
import kotlin.time.TimeSource

fun main(args: Array<String>) {
    val output = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(RectEulerWitnessLab, args, stdout = output)
}

private object RectEulerWitnessLab : BenchSuite by KlauseLabSuite {
    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val solved = KlauseLabSuite.run(case, context)
        val details = solved.details ?: return solved
        if (solved.status != BenchStatus.SUCCESS || details["feasible"]?.jsonPrimitive?.content != "true") return solved
        val checked = try {
            checkWitnesses(case, context, details)
        } catch (failure: InterruptedException) {
            Thread.currentThread().interrupt()
            throw failure
        } catch (failure: Exception) {
            val unchecked = buildJsonObject {
                put("state", "unchecked")
                put("reason", failure.message ?: "checker setup failed")
            }
            JsonObject(mapOf("first" to unchecked, "final" to unchecked))
        }
        return solved.copy(
            details = JsonObject(details + ("rectEulerOriginal" to checked)),
            artifacts = solved.artifacts + context.artifacts("source-check"),
        )
    }

    private fun checkWitnesses(case: BenchCase, context: BenchContext, details: JsonObject): JsonObject {
        val source = LabInputs.path(case.inputs.single { it.role == "model" }, context)
        require(source.fileName.toString() == "RectEuler_max_clique.mzn")
        val data = LabInputs.path(case.inputs.single { it.role == "data" }, context)
        val compiler = LabInputs.path(case.inputs.single { it.role == "compiler" }, context)
        val stdout = context.outputDirectory.resolve("report/cli.stdout")
        val first = Files.lines(stdout).use { lines ->
            lines.takeWhile { it.trim() != "----------" }.filter { !it.startsWith("%") }.toList().joinToString("\n")
        }
        val final = details["finalWitness"]?.jsonPrimitive?.content ?: ""
        val check = RectEulerPointCheck(context, source, data, compiler)
        val diagnostics = context.outputDirectory.resolve("report/cli.stderr")
        val offered = Files.newBufferedReader(diagnostics).useLines { lines ->
            lines.mapNotNull { CONNECTED.matchEntire(it)?.destructured?.let { (worker, score) ->
                score.toLongOrNull()?.let { worker to it }
            } }.toSet()
        }
        val canonical = (details["attribution"] as? JsonArray).orEmpty().mapNotNull { event ->
            val point = event.jsonObject
            val worker = point["label"]?.jsonPrimitive?.content ?: return@mapNotNull null
            point["exactObjective"]?.jsonPrimitive?.content?.toLongOrNull()
                ?.let { worker to it }?.takeIf { it in offered }
        }.toSet()
        val scores = canonical.mapTo(HashSet()) { it.second }
        val points = linkedMapOf<Long, String>()
        if (canonical.isNotEmpty()) Files.newBufferedReader(stdout).useLines { lines ->
            var score: Long? = null
            val witness = ArrayList<String>()
            for (line in lines) {
                if (line.startsWith("% objective=")) {
                    score = line.substringAfter("=").trim().toLongOrNull()?.takeIf { it in scores }
                    witness.clear()
                } else if (line.trim() == "----------") {
                    score?.let { points[it] = witness.joinToString("\n") }
                    score = null
                } else if (score != null && !line.startsWith("%")) {
                    witness.add(line)
                }
            }
        }
        return buildJsonObject {
            put("first", check.point("first", first, OBJECTIVE.find(first)?.groupValues?.get(1)?.toLongOrNull()))
            put("final", check.point("final", final, details["exactObjective"]?.jsonPrimitive?.content?.toLongOrNull()))
            put("connectedWorkerPoints", JsonArray(offered.map { (worker, score) -> buildJsonObject {
                put("worker", worker)
                put("objective", score)
            } }))
            put("connected", JsonArray(canonical.map { (worker, score) ->
                JsonObject(check.point("connected-$score", points[score].orEmpty(), score) +
                    ("worker" to JsonPrimitive(worker)))
            }))
        }
    }
}

private val OBJECTIVE = Regex("(?m)^_objective\\s*=\\s*(-?\\d+);\\s*$")
private val CONNECTED = Regex("""% \[\d+ ms] (alns/\S+) connected Diffn incumbent (-?\d+) axis=-?\d+ rectangles=\d+""")

private class RectEulerPointCheck(
    private val context: BenchContext,
    private val model: Path,
    private val data: Path,
    private val compiler: Path,
) {
    fun point(label: String, witness: String, objective: Long?): JsonObject {
        val started = TimeSource.Monotonic.markNow()
        val root = Files.createDirectories(context.outputDirectory.resolve("source-check/$label"))
        Files.writeString(root.resolve("witness.dzn"), witness)
        val failure = try {
            verify(root, witness, requireNotNull(objective))
            null
        } catch (failure: InterruptedException) {
            throw failure
        } catch (failure: Exception) {
            failure
        }
        return buildJsonObject {
            put("state", if (failure == null) "valid" else "unchecked")
            failure?.let { put("reason", it.message ?: "checker failure") }
            put("witnessSha256", sha256(witness.toByteArray()))
            put("sourceSha256", sha256(Files.readAllBytes(model)))
            put("dataSha256", sha256(Files.readAllBytes(data)))
            objective?.let { put("objective", it) }
            put("elapsedMs", started.elapsedNow().inWholeMilliseconds)
        }
    }

    private fun verify(root: Path, witness: String, objective: Long) {
        val assignments = PIN.findAll(witness).toList()
        require(assignments.map { it.groupValues[1] }.sorted() == POINT_VARIABLES.sorted()) { "incomplete point" }
        val pins = Files.writeString(root.resolve("point.dzn"), assignments.joinToString("\n") { it.value })
        val trace = Files.writeString(root.resolve("trace.mzn"),
            "constraint trace_stdout(\"SOURCE_OBJECTIVE=\" ++ show(fix(total_container_perimeter + enclosing)) ++ \"\\n\", true);\n")
        val wrong = Files.writeString(root.resolve("wrong-objective.mzn"),
            "constraint (total_container_perimeter + enclosing) = ${Math.addExact(objective, 1L)};\n")
        val standard = Files.writeString(root.resolve("standard.msc"), buildJsonObject {
            put("id", "org.minizinc.standard-point-check")
            put("name", "MiniZinc standard point compiler")
            put("description", "Compile grounded standard MiniZinc models")
            put("version", "1")
            put("mznlib", compiler.resolve("share/minizinc/std").toString())
            val disabledSolver = listOf(Path.of("/bin/false"), Path.of("/usr/bin/false")).first(Files::isExecutable)
            put("executable", disabledSolver.toString())
            put("tags", JsonArray(listOf("cp", "int", "float", "set").map(::JsonPrimitive)))
            put("stdFlags", JsonArray(emptyList()))
            put("supportsMzn", false)
            put("supportsFzn", true)
            put("needsSolns2Out", true)
            put("needsMznExecutable", false)
            put("needsStdlibDir", false)
            put("isGUIApplication", false)
        }.toString())
        val original = compile(root, "original", standard, pins, trace)
        val vars = original.first.filter { it.startsWith("var ") }
        require(vars.size == 1 && vars.single().startsWith("var $objective..$objective: ")) { "source is not fully grounded" }
        for (row in original.first.filter { it.startsWith("constraint ") }) {
            val values = MAX_ROW.matchEntire(row)?.groupValues?.drop(1)?.map(String::toLong)
            require(values != null && maxOf(values[0], values[1]) == values[2]) { "source rejected a grounded row" }
        }
        require(original.second.filter { it["type"]?.jsonPrimitive?.content == "trace" }
            .map { it["message"]?.jsonPrimitive?.content }.toSet() == setOf("SOURCE_OBJECTIVE=$objective\n"))
        require(original.second.none { it["type"]?.jsonPrimitive?.content in setOf("warning", "error") })
        val negative = compile(root, "wrong", standard, pins, trace, wrong)
        require("constraint bool_eq(false,true);" in negative.first)
        require(negative.second.any { it["type"]?.jsonPrimitive?.content == "warning" &&
            it["message"]?.jsonPrimitive?.content?.contains("inconsistency") == true })
    }

    private fun compile(root: Path, name: String, standard: Path, pins: Path, trace: Path, vararg extra: Path):
        Pair<List<String>, List<JsonObject>> {
        val fzn = root.resolve("$name.fzn")
        val command = listOf(
            compiler.resolve("bin/minizinc").toString(), "--compile", "--solver",
            standard.toString(), "--stdlib-dir",
            compiler.resolve("share/minizinc").toString(), "-G", "std", "--random-seed", "1", "--json-stream",
            "--no-output-ozn", "-O1", "-D", "mzn_ignore_symmetry_breaking_constraints=false; mzn_ignore_redundant_constraints=false;",
            "--fzn", fzn.toString(), trace.toString(), model.toString(), data.toString(), pins.toString(),
        ) + extra.map(Path::toString)
        val log = root.resolve("$name.jsonl")
        Files.writeString(root.resolve("$name-command.json"), Reports.json.encodeToString(command))
        val process = ProcessBuilder(command).directory(root.toFile()).redirectErrorStream(true)
            .redirectOutput(log.toFile()).start()
        try {
            process.outputStream.close()
            check(process.waitFor(8, TimeUnit.SECONDS)) { "external source check timed out" }
            check(process.exitValue() == 0) { "external compiler failed" }
        } finally {
            if (process.isAlive) {
                process.descendants().use { descendants -> descendants.forEach { it.destroyForcibly() } }
                process.destroyForcibly()
            }
        }
        val json = Files.readAllLines(log).filter { it.startsWith("{") }
            .map { Reports.json.parseToJsonElement(it).jsonObject }
        return Files.readAllLines(fzn) to json
    }

    companion object {
        private val POINT_VARIABLES = listOf("x", "y", "mx", "my", "cx_min", "cy_min", "cx_max", "cy_max",
            "c_width", "c_height", "d")
        private val PIN = Regex("(?m)^(${POINT_VARIABLES.joinToString("|")})\\s*=\\s*[-0-9\\s,\\[\\]]+;")
        private val MAX_ROW = Regex("constraint int_max\\((-?\\d+),(-?\\d+),(-?\\d+)\\);")
    }
}
