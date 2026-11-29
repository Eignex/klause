package com.eignex.klause.bench.lab

import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchMetric
import com.eignex.lab.bench.BenchProtocol
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResources
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchSuite
import com.eignex.lab.bench.MetricDirection
import kotlinx.serialization.json.double
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import java.io.File
import java.nio.file.Files
import java.util.concurrent.TimeUnit

/** Paired fixed-node source-authority cut measurements on Boolean packing and cardinality. */
fun main(args: Array<String>) {
    val output = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(IntegerAuthorityCutsSuite, args, stdout = output)
}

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
        require(shapes.all {
            val size = it.substringAfter('-').toIntOrNull()
            it.substringBefore('-') in setOf("cycle", "matching") && size != null && size in 3..31 && size % 2 == 1
        })
        return shapes.flatMap { shape ->
            seeds.map { seed ->
                val key = "$shape/seed-$seed/nodes-$nodes/incumbent-$incumbent"
                BenchCase(key, parameters = mapOf("shape" to shape, "seed" to "$seed", "node-limit" to "$nodes",
                    "aggregate" to "$aggregate", "incumbent" to "$incumbent"), resources = BenchResources(1, 2048, 90),
                    attributes = mapOf("suite" to "integer-authority-cuts", "problem" to shape, "seed" to "$seed",
                        "comparisonKey" to key, "pairKey" to key, "recordSchema" to "integer-authority-cuts-v1"))
            }
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val profile = CorpusFetcher.workspaceRoot().resolve("klause/build/lp-profile/jvm")
        val classpath = listOf(profile.resolve("classes"), profile.resolve("lib/*")).joinToString(File.pathSeparator)
        val output = context.outputDirectory
        Files.createDirectories(output)
        val report = output.resolve("cuts.json")
        val java = File(System.getProperty("java.home"), "bin/java").absolutePath
        val args = listOf(java, "-Xmx512m", "-XX:ActiveProcessorCount=1", "--enable-native-access=ALL-UNNAMED",
            "--add-modules=jdk.incubator.vector", "-cp", classpath,
            "com.eignex.klause.bench.profile.IntegerAuthorityCutsProfile",
            case.parameters.getValue("shape"), case.parameters.getValue("seed"),
            case.parameters.getValue("node-limit"), case.parameters.getValue("aggregate"),
            case.parameters.getValue("incumbent"), output.toAbsolutePath().toString())
        val process = ProcessBuilder(args).redirectErrorStream(true)
            .redirectOutput(output.resolve("profile.log").toFile())
            .start()
        try {
            check(process.waitFor(75, TimeUnit.SECONDS)) { "Integer source cut profile timed out" }
            check(process.exitValue() == 0) { "Integer source cut profile failed. See profile.log." }
        } finally {
            if (process.isAlive) process.destroyForcibly()
        }
        val details = BenchProtocol.json.parseToJsonElement(Files.readString(report)).jsonObject
        val metrics = listOf("searchNs" to "ns", "decisions" to "nodes", "fundedWork" to "work").map { (name, unit) ->
            BenchMetric(name, details.getValue(name).jsonPrimitive.double, unit, MetricDirection.LOWER)
        }
        return BenchResult(case.id, metrics = metrics, artifacts = context.artifacts(), details = details)
    }
}
