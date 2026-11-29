package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.SolveEvidence
import com.eignex.klause.bench.runner.MiniZincCompatibility
import com.eignex.klause.bench.source.CommittedCorpusIndexes
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResources
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchStatus
import com.eignex.lab.bench.BenchSuite
import kotlinx.serialization.Serializable
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.encodeToJsonElement
import kotlinx.serialization.json.put
import java.io.File
import java.security.MessageDigest
import java.util.HexFormat
import java.util.concurrent.TimeUnit

fun main(args: Array<String>) {
    val stdout = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(MiniZincPointReplay, args, stdout = stdout)
}

private object MiniZincPointReplay : BenchSuite {
    private val json = Json { encodeDefaults = true }
    private val array = Regex("""(?m)^([xy])\s*=\s*\[([0-9,\s]+)]\s*;\s*$""")
    private val flatArray = Regex("""array \[1\.\.(\d+)] of int: (\w+) = \[([\d, -]+)];""")
    private val flatIndex = Regex("""var (\d+)\.\.(\d+): (\w+) ::var_is_introduced\s*;""")
    private val flatOutput = Regex("""array \[1\.\.52] of var int: x:: output_array\(\[1\.\.52]\) = \[([\d, -]+)];""")
    private val flatElement = Regex("""constraint array_int_element\((\w+),\s*(\w+),\s*(-?\d+)\);""")
    private val flatSolve = Regex("""solve\s*(?::: int_search\(x,input_order,indomain_min,complete\))?\s+satisfy;""")
    private const val collection = "mzn-challenge"

    override fun describe() = BenchDescriptor("minizinc-point-replay", "Ground source check of Black Hole points")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val index = checkNotNull(CommittedCorpusIndexes.load(collection))
        val points = json.decodeFromString<List<Point>>(request.parameters.getValue("points"))
        require(points.isNotEmpty())
        return points.map { point ->
            fun source(path: String, role: String, sha: String): BenchInput {
                val stored = checkNotNull(index.entry(path)).sha256
                require(stored == sha)
                return BenchInput("$collection/$path", BenchInputRoot.CORPUS, role, sha)
            }
            require(point.model == "2013/black-hole/black-hole.mzn")
            require(point.id.matches(Regex("2013/black-hole/[0-9]+")) && point.data == "${point.id}.dzn")
            require(point.witnessSha256 == digest(point.witness))
            val key = "${point.id}/${point.witnessSha256}"
            BenchCase(
                id = key,
                parameters = mapOf("point" to json.encodeToString(point)),
                resources = BenchResources(1, 4096, 180),
                inputs = listOf(source(point.model, "model", point.modelSha256), source(point.data, "data", point.dataSha256)),
                attributes = mapOf("suite" to "mzn-point-replay", "problem" to point.id, "format" to "MINIZINC",
                    "comparisonKey" to key, "pairKey" to key, "recordSchema" to "ground-mzn-point-v1"),
            )
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        LabInputs.verify(case, context)
        val point = json.decodeFromString<Point>(case.parameters.getValue("point"))
        check(point.witnessSha256 == digest(point.witness))
        val model = LabInputs.path(case.inputs.single { it.role == "model" }, context).toFile()
        val data = LabInputs.path(case.inputs.single { it.role == "data" }, context).toFile()
        val sourceHashes = SolveEvidence.fileHashes(mapOf("model" to model, "data" to data))
        check(sourceHashes == mapOf("model" to point.modelSha256, "data" to point.dataSha256))

        val arrays = array.findAll(point.witness).map { match ->
            match.groupValues[1] to match.groupValues[2].split(',').map { it.trim().toInt() }
        }.toList()
        check(arrays.map { it.first }.sorted() == listOf("x", "y"))
        val (x, y) = arrays.toMap().let { it.getValue("x") to it.getValue("y") }
        check(x.size == 52 && y.size == 52)

        val directory = context.outputDirectory.toFile()
        val config = File(directory, "standard-flat.msc")
        config.writeText("""
            {"id":"com.eignex.ground-check","version":"1","name":"Ground source check",
            "executable":"/bin/false","supportsFzn":true,"supportsMzn":false}
        """.trimIndent())
        val checkValid = compile(directory, config, "point", model, data, x, y)
        val wrongY = y.toMutableList().also { it[0] = it[1] }
        val checkInvalid = compile(directory, config, "inconsistent", model, data, x, wrongY)
        check(checkValid == "ground-satisfied") { "Original-source point: $checkValid" }
        check(checkInvalid == "inconsistent") { "Negative control: $checkInvalid" }

        val receipt = buildJsonObject {
            put("status", "valid")
            put("policy", "ground-minizinc-standard-element-check-v1")
            put("compiler", json.encodeToJsonElement(MiniZincCompatibility.compiler))
            put("flatConfigSha256", SolveEvidence.fileHashes(mapOf("config" to config)).getValue("config"))
            put("problem", point.id)
            put("modelSha256", point.modelSha256)
            put("dataSha256", point.dataSha256)
            put("witnessSha256", point.witnessSha256)
            put("fixedVariables", 104)
            put("negativeControl", checkInvalid)
            put("originalVariablesFixed", true)
            put("residualFragment", "constant-array-elements-with-ground-results")
        }
        val artifact = File(directory, "witness-check.json")
        artifact.writeText(receipt.toString())
        return BenchResult(case.id, BenchStatus.SUCCESS, artifacts = listOf(context.artifact(artifact.name)),
            details = receipt)
    }

    private fun compile(
        directory: File,
        config: File,
        label: String,
        model: File,
        data: File,
        x: List<Int>,
        y: List<Int>,
    ): String {
        val wrapper = File(directory, "$label.mzn")
        val path = model.path.replace("\\", "\\\\").replace("\"", "\\\"")
        wrapper.writeText("""
            include "$path";
            constraint x = [${x.joinToString()}];
            constraint y = [${y.joinToString()}];
        """.trimIndent())
        val fzn = File(directory, "$label.fzn")
        val log = File(directory, "$label.log")
        val proc = ProcessBuilder(
            MiniZincCompatibility.compiler.executable, "--compile", "--solver", config.path,
            "--output-fzn-to-file", fzn.path, wrapper.path, data.path,
        ).redirectErrorStream(true).redirectOutput(log).start()
        if (!proc.waitFor(45, TimeUnit.SECONDS)) {
            proc.destroyForcibly().waitFor()
            error("MiniZinc ground check exceeded 45 seconds")
        }
        val logText = log.readText()
        val flat = if (fzn.isFile) fzn.readLines().map { it.substringBefore('%').trim() }.filter { it.isNotBlank() }
        else emptyList()
        if ("model inconsistency" in logText.lowercase() || flat.any {
                it.matches(Regex("""constraint\s+bool_eq\(false,\s*true\);"""))
            }) return "inconsistent"
        if (proc.exitValue() != 0) return "compiler error ${proc.exitValue()}: ${logText.take(300)}"
        return if (checkResidualElements(flat, x)) "ground-satisfied" else "unsupported or false residual FlatZinc"
    }

    private data class Element(val array: String, val value: Int)

    private fun checkResidualElements(flat: List<String>, fixedOutput: List<Int>): Boolean {
        val arrays = HashMap<String, List<Int>>()
        val indices = HashMap<String, IntRange>()
        val constraints = HashMap<String, MutableList<Element>>()
        var output = false
        var solve = false
        for (line in flat) {
            val declaration = flatArray.matchEntire(line)
            val index = flatIndex.matchEntire(line)
            val element = flatElement.matchEntire(line)
            val result = flatOutput.matchEntire(line)
            when {
                declaration != null -> {
                    val (size, name, values) = declaration.destructured
                    val integers = values.split(',').map { it.trim().toInt() }
                    if (size.toInt() != integers.size || arrays.put(name, integers) != null) return false
                }
                index != null -> {
                    val (lo, hi, name) = index.destructured
                    if (indices.put(name, lo.toInt()..hi.toInt()) != null) return false
                }
                element != null -> {
                    val (name, table, value) = element.destructured
                    constraints.getOrPut(name) { ArrayList() }.add(Element(table, value.toInt()))
                }
                result != null -> {
                    val values = result.groupValues[1].split(',').map { it.trim().toInt() }
                    if (output || values != fixedOutput) return false
                    output = true
                }
                flatSolve.matches(line) -> {
                    if (solve) return false
                    solve = true
                }
                else -> return false
            }
        }
        if (!output || !solve || indices.keys != constraints.keys) return false
        return constraints.all { (name, requirements) ->
            indices.getValue(name).any { position ->
                requirements.all { request -> arrays[request.array]?.getOrNull(position - 1) == request.value }
            }
        }
    }
}

@Serializable
private data class Point(
    val id: String,
    val model: String,
    val data: String,
    val modelSha256: String,
    val dataSha256: String,
    val witness: String,
    val witnessSha256: String,
)

private fun digest(value: String): String =
    HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(value.encodeToByteArray()))
