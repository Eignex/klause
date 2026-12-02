package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchResult
import java.nio.file.Files
import java.util.Base64
import java.util.zip.GZIPInputStream
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put

private const val REFERENCE_OUTPUT_LIMIT = 16 * 1024 * 1024
private val solutionSeparator = Regex("(?m)^[ \\t]*----------[ \\t]*$")
private val assignment = Regex("^\\s*[A-Za-z_][A-Za-z_0-9]*\\s*=")
private val sourceObjective = Regex("(?m)^_objective\\s*=\\s*(-?\\d+);\\s*$")

internal fun checkReferenceLayouts(
    case: BenchCase,
    context: BenchContext,
    checker: RectEulerPointCheck,
    hashes: Map<String, String>,
): BenchResult {
    val p = case.parameters
    val bytes = GZIPInputStream(Base64.getDecoder().decode(p.getValue("reference-output")).inputStream()).use {
        it.readNBytes(REFERENCE_OUTPUT_LIMIT + 1)
    }
    val outputSha = sha256(bytes)
    require(bytes.size <= REFERENCE_OUTPUT_LIMIT && outputSha == p.getValue("reference-output-sha"))
    val complete = solutionSeparator.split(bytes.decodeToString(throwOnInvalidSequence = true)).dropLast(1)
    require(complete.isNotEmpty())
    val receipts = context.outputDirectory.resolve("reference-checks.jsonl")
    var valid = 0
    Files.newBufferedWriter(receipts).use { writer ->
        for ((index, block) in complete.withIndex()) {
            val witness = block.lineSequence().filter { line ->
                val trimmed = line.trim()
                trimmed.isNotEmpty() && !trimmed.startsWith('%') && !trimmed.startsWith("=====")
            }.dropWhile { !assignment.containsMatchIn(it) }.joinToString("\n")
            val objective = sourceObjective.findAll(witness).singleOrNull()?.groupValues?.get(1)?.toLongOrNull()
            val receipt = checker.point("layout-${index + 1}", witness, objective,
                retainValidEvidence = index == 0 || index == complete.lastIndex)
            if (receipt["state"]?.jsonPrimitive?.content == "valid") valid++
            writer.appendLine(buildJsonObject {
                put("index", index + 1)
                put("check", receipt)
            }.toString())
        }
    }
    return BenchResult(case.id, artifacts = context.artifacts("source-check") + context.artifacts("reference-checks.jsonl"),
        details = buildJsonObject {
            put("state", if (valid == complete.size) "valid" else "unchecked")
            put("count", complete.size)
            put("checkedValid", valid)
            put("referenceOutputSha256", outputSha)
            put("sourceSha256", hashes.getValue("model"))
            put("dataSha256", hashes.getValue("data"))
        })
}
