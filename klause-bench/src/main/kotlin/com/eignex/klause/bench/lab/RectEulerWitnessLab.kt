package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.report.Reports
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchStatus
import com.eignex.lab.bench.BenchSuite
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put
import java.nio.file.Files
import java.nio.file.Path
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
        val checked = buildJsonObject {
            put("first", check.point("first", first, OBJECTIVE.find(first)?.groupValues?.get(1)?.toLongOrNull()))
            put("final", check.point("final", final, details["exactObjective"]?.jsonPrimitive?.content?.toLongOrNull()))
        }
        return solved.copy(
            details = JsonObject(details + ("rectEulerOriginal" to checked)),
            artifacts = solved.artifacts + context.artifacts("source-check"),
        )
    }
}

private val OBJECTIVE = Regex("(?m)^_objective\\s*=\\s*(-?\\d+);\\s*$")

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
        val result = runCatching { requireNotNull(objective); verify(root, label, witness, objective) }
        return buildJsonObject {
            put("state", if (result.isSuccess) "valid" else "unchecked")
            result.exceptionOrNull()?.let { put("reason", it.message ?: it::class.simpleName ?: "checker failure") }
            put("witnessSha256", sha256(witness.toByteArray()))
            put("sourceSha256", sha256(Files.readAllBytes(model)))
            put("dataSha256", sha256(Files.readAllBytes(data)))
            objective?.let { put("objective", it) }
            put("elapsedMs", started.elapsedNow().inWholeMilliseconds)
        }
    }

    private fun verify(root: Path, label: String, witness: String, objective: Long) {
        val assignments = PIN.findAll(witness).toList()
        require(assignments.map { it.groupValues[1] }.sorted() == POINT_VARIABLES.sorted()) { "incomplete point" }
        val pins = Files.writeString(root.resolve("point.dzn"), assignments.joinToString("\n") { it.value })
        val trace = Files.writeString(root.resolve("trace.mzn"),
            "constraint trace_stdout(\"SOURCE_OBJECTIVE=\" ++ show(fix(total_container_perimeter + enclosing)) ++ \"\\n\", true);\n")
        val wrong = Files.writeString(root.resolve("wrong-objective.mzn"),
            "constraint (total_container_perimeter + enclosing) = ${Math.addExact(objective, 1L)};\n")
        val original = compile(root, label, "original", pins, trace)
        val vars = original.first.filter { it.startsWith("var ") }
        require(vars.size == 1 && vars.single().startsWith("var $objective..$objective: ")) { "source is not fully grounded" }
        for (row in original.first.filter { it.startsWith("constraint ") }) {
            val values = MAX_ROW.matchEntire(row)?.groupValues?.drop(1)?.map(String::toLong)
            require(values != null && maxOf(values[0], values[1]) == values[2]) { "source rejected a grounded row" }
        }
        require(original.second.filter { it["type"]?.jsonPrimitive?.content == "trace" }
            .map { it["message"]?.jsonPrimitive?.content }.toSet() == setOf("SOURCE_OBJECTIVE=$objective\n"))
        require(original.second.none { it["type"]?.jsonPrimitive?.content in setOf("warning", "error") })
        val negative = compile(root, label, "wrong", pins, trace, wrong)
        require("constraint bool_eq(false,true);" in negative.first)
        require(negative.second.any { it["type"]?.jsonPrimitive?.content == "warning" &&
            it["message"]?.jsonPrimitive?.content?.contains("inconsistency") == true })
    }

    private fun compile(root: Path, label: String, name: String, pins: Path, trace: Path, vararg extra: Path):
        Pair<List<String>, List<JsonObject>> {
        val fzn = root.resolve("$name.fzn")
        val command = listOf(
            compiler.resolve("bin/minizinc").toString(), "--compile", "--solver",
            compiler.resolve("share/minizinc/solvers/gecode.msc").toString(), "--stdlib-dir",
            compiler.resolve("share/minizinc").toString(), "-G", "std", "--random-seed", "1", "--json-stream",
            "--no-output-ozn", "-O1", "-D", "mzn_ignore_symmetry_breaking_constraints=false; mzn_ignore_redundant_constraints=false;",
            "--fzn", fzn.toString(), trace.toString(), model.toString(), data.toString(), pins.toString(),
        ) + extra.map(Path::toString)
        val log = "source-check/$label/$name.jsonl"
        check(context.process(command, log) == 0) { "external compiler failed" }
        val json = Files.readAllLines(context.outputDirectory.resolve(log)).filter { it.startsWith("{") }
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
