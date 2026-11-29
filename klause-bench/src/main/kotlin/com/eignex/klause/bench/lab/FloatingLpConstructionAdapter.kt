package com.eignex.klause.bench.lab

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
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.double
import kotlinx.serialization.json.jsonPrimitive
import java.io.File
import java.nio.file.Files
import java.nio.file.Path

fun main(args: Array<String>) {
    BenchCli.execute(FloatingLpConstructionSuite, args)
}

private object FloatingLpConstructionSuite : BenchSuite {
    override fun describe() = BenchDescriptor("floating-lp-construction", "Sparse floating LP builder cost")

    override fun plan(request: BenchRequest): List<BenchCase> {
        require(request.parameters.keys == setOf("seeds"))
        val seeds = request.parameters.getValue("seeds").split(',').map(String::toInt).distinct()
        return listOf("row-sparse", "wide-sparse").flatMap { shape ->
            seeds.map { seed ->
                val id = "floating-lp-construction/$shape-$seed"
                BenchCase(
                    id,
                    parameters = mapOf("shape" to shape, "seed" to seed.toString()),
                    resources = BenchResources(cpus = 1, memoryMiB = 1536, timeoutSeconds = 90),
                    attributes = mapOf(
                        "suite" to "floating-lp-construction",
                        "problem" to "$shape-$seed",
                        "pairKey" to id,
                    ),
                )
            }
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val root = requireNotNull(context.worktree)
        val profile = root.resolve("klause/build/lp-profile/jvm")
        val classpath = listOf(profile.resolve("classes"), profile.resolve("lib/*")).joinToString(File.pathSeparator)
        val output = context.outputDirectory.resolve("construction.json")
        val command = listOf(
            Path.of(System.getProperty("java.home"), "bin", "java").toString(),
            "-Xms512m", "-Xmx512m", "-XX:ActiveProcessorCount=1", "-XX:+UseSerialGC",
            "-cp", classpath, "com.eignex.klause.bench.profile.FloatingLpConstructionKt",
            case.parameters.getValue("shape"), case.parameters.getValue("seed"), output.toString(),
        )
        check(context.process(command, "child.log") == 0) { "Floating LP construction process failed" }
        val report = BenchProtocol.json.decodeFromString<JsonObject>(Files.readString(output))
        return BenchResult(
            case.id,
            metrics = listOf(
                BenchMetric("buildMedian", report.getValue("medianNanos").jsonPrimitive.double, "ns", MetricDirection.LOWER),
                BenchMetric("buildAllocationMedian", report.getValue("medianBytes").jsonPrimitive.double, "B", MetricDirection.LOWER),
            ),
            artifacts = listOf(context.artifact("construction.json"), context.artifact("child.log")),
            details = report,
        )
    }
}
