package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.sha256
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchMetric
import com.eignex.lab.bench.BenchProtocol
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResources
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchSuite
import com.eignex.lab.bench.MetricDirection
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.boolean
import kotlinx.serialization.json.double
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.TimeUnit
import kotlin.random.Random

/** Paired fixed-node source-authority cut measurements on Boolean packing and cardinality. */
fun main(args: Array<String>) = runLabSuite(args, IntegerAuthorityCutsSuite)

internal object IntegerAuthorityCutsSuite : BenchSuite {
    override fun describe() = BenchDescriptor("integer-authority-cuts", "Checked source cuts on exact OPB models")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val params = request.parameters
        require(params.keys.all { it in setOf("shapes", "seeds", "node-limit", "aggregate", "incumbent") })
        val shapes = (params["shapes"] ?: "cycle-5,cycle-13,matching-5,matching-7").split(',')
        val seeds = (params["seeds"] ?: "1,3,7").split(',').map(String::toLong)
        val nodes = (params["node-limit"] ?: "256").toLong().also { require(it in 1L..100_000L) }
        val aggregate = (params["aggregate"] ?: "true").toBooleanStrict()
        val incumbent = (params["incumbent"] ?: "true").toBooleanStrict()
        require(shapes.distinct().size == shapes.size && seeds.distinct().size == seeds.size)
        return shapes.flatMap { shape ->
            seeds.map { seed ->
                val hash = fixture(shape, seed).hash
                val key = "$shape/seed-$seed/nodes-$nodes/incumbent-$incumbent/$hash"
                BenchCase(key, parameters = mapOf("shape" to shape, "seed" to "$seed", "node-limit" to "$nodes",
                    "aggregate" to "$aggregate", "incumbent" to "$incumbent", "source-sha256" to hash),
                    resources = BenchResources(1, 2048, 90),
                    attributes = mapOf("suite" to "integer-authority-cuts", "problem" to shape, "seed" to "$seed",
                        "comparisonKey" to key, "pairKey" to key, "recordSchema" to "integer-authority-cuts-v1"))
            }
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val params = case.parameters
        val shape = params.getValue("shape")
        val seed = params.getValue("seed")
        val fixture = fixture(shape, seed.toLong())
        check(fixture.hash == params.getValue("source-sha256")) { "Generated OPB differs from the planned source" }
        val report = Files.createDirectories(context.reportPath())
        val source = report.resolve("source.opb")
        Files.writeString(source, fixture.text)
        val common = listOf(source.toString(), fixture.hash, params.getValue("aggregate"))
        val deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(75)
        val root = profile(report, "root", common, deadline)
        val searchParams = common + listOf(seed, params.getValue("node-limit"),
            params.getValue("incumbent"), fixture.incumbent.joinToString(","))
        val search = profile(report, "search", searchParams, deadline)
        val details = JsonObject(root + search + mapOf("shape" to JsonPrimitive(shape)))
        val checked = details.getValue("optimumChecked").jsonPrimitive.boolean
        val metrics = if (checked) {
            listOf("searchNs" to "ns", "decisions" to "nodes", "fundedWork" to "work").map { (name, unit) ->
                BenchMetric(name, details.getValue(name).jsonPrimitive.double, unit, MetricDirection.LOWER)
            }
        } else emptyList()
        return BenchResult(case.id, metrics = metrics, artifacts = context.artifacts(), details = details)
    }

    private fun profile(report: Path, phase: String, parameters: List<String>, deadline: Long): JsonObject {
        val result = report.resolve("$phase.json")
        LabRuntime.profile("IntegerAuthorityCutsProfile", heap = listOf("-Xmx512m"),
            listOf(phase, result.toString()) + parameters, report.resolve("$phase.log"), deadline - System.nanoTime())
        return BenchProtocol.json.parseToJsonElement(Files.readString(result)).jsonObject
    }

    private class Fixture(val text: String, val incumbent: List<Int>) {
        val hash: String = sha256(text.toByteArray())
    }

    private fun fixture(shape: String, seed: Long): Fixture {
        val size = shape.substringAfter('-').toInt().also { require(it in 3..31 && it % 2 == 1) }
        val edges = when (shape.substringBefore('-')) {
            "cycle" -> List(size) { it to (it + 1) % size }
            "matching" -> (0 until size).flatMap { a -> (a + 1 until size).map { b -> a to b } }
            else -> error("Unknown source shape $shape")
        }
        val matching = shape.startsWith("matching-")
        val permutation = edges.indices.shuffled(Random(seed))
        fun name(variable: Int) = "x${permutation[variable] + 1}"
        val text = buildString {
            appendLine("* #variable= ${edges.size} #constraint= $size")
            appendLine(edges.indices.joinToString(" ", prefix = "min: ", postfix = " ;") { "-1 ${name(it)}" })
            for (row in 0 until size) {
                val members = if (matching) edges.indices.filter { edges[it].let { (a, b) -> a == row || b == row } }
                else listOf(row, (row + 1) % size)
                appendLine(members.joinToString(" ", postfix = " <= 1 ;") { "+1 ${name(it)}" })
            }
        }
        val incumbent = List(size / 2) { index ->
            val edge = if (matching) edges.indexOf(2 * index to (2 * index + 1)) else 2 * index
            permutation[edge] + 1
        }
        return Fixture(text, incumbent)
    }
}
