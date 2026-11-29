package com.eignex.klause.bench.lab

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsModel
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.SemanticRational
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
import com.sun.management.ThreadMXBean
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.lang.management.ManagementFactory
import java.nio.file.Files
import kotlin.random.Random

fun main(args: Array<String>) = BenchCli.execute(MpsCopySuite, args)

private object MpsCopySuite : BenchSuite {
    private const val exact = 9_007_199_254_740_993L
    private val sizes = listOf(1024, 4096, 16384)

    @Volatile
    private var consumed: MpsModel? = null

    override fun describe() = BenchDescriptor("mps-copy", "Parsed MPS copy reconciliation cost")

    override fun plan(request: BenchRequest): List<BenchCase> = sizes.flatMap { size ->
        listOf("edited", "unchanged").flatMap { mode ->
            listOf(1, 3, 7).map { seed ->
                val problem = "$mode-$size"
                val id = "$problem/seed-$seed"
                BenchCase(id, parameters = mapOf("size" to "$size", "mode" to mode, "seed" to "$seed"),
                    resources = BenchResources(1, 1536, 120), attributes = mapOf(
                        "suite" to "mps-copy", "problem" to problem, "comparisonKey" to id, "pairKey" to id,
                        "recordSchema" to "mps-copy-v1", "seed" to "$seed",
                    ))
            }
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val size = case.parameters.getValue("size").toInt()
        val seed = case.parameters.getValue("seed").toLong()
        val midpoint = Random(seed).nextInt(size / 4, 3 * size / 4)
        val edited = case.parameters.getValue("mode") == "edited"
        val model = Mps.parse(buildString {
            append("ROWS\n N OBJ\n")
            repeat(size) { append(" L R$it\n") }
            append("COLUMNS\n")
            repeat(size) { append(" X$it R$it $exact\n") }
            append("RHS\n")
            repeat(size) { append(" RHS R$it $exact\n") }
            append("ENDATA\n")
        })
        val rows = if (edited) model.constraints.toMutableList().apply { this[midpoint] = this[midpoint].copy() }
        else model.constraints
        val measurement = ManagementFactory.getThreadMXBean() as ThreadMXBean
        check(measurement.isThreadCpuTimeSupported && measurement.isThreadAllocatedMemorySupported)
        measurement.isThreadCpuTimeEnabled = true
        measurement.isThreadAllocatedMemoryEnabled = true
        val thread = Thread.currentThread().threadId()
        val copies = (32768 / size).coerceAtLeast(4)
        val warmupEnd = System.nanoTime() + 1_000_000_000L
        do {
            consumed = model.copy(constraints = rows)
        } while (System.nanoTime() < warmupEnd)
        val wall = LongArray(7)
        val cpu = LongArray(wall.size)
        val bytes = LongArray(wall.size)
        for (sample in wall.indices) {
            val bytesStart = measurement.getThreadAllocatedBytes(thread)
            val cpuStart = measurement.currentThreadCpuTime
            val wallStart = System.nanoTime()
            repeat(copies) { consumed = model.copy(constraints = rows) }
            wall[sample] = System.nanoTime() - wallStart
            cpu[sample] = measurement.currentThreadCpuTime - cpuStart
            bytes[sample] = measurement.getThreadAllocatedBytes(thread) - bytesStart
        }
        val copied = checkNotNull(consumed)
        val source = checkNotNull(copied.toLinearSourceProblem())
        check(copied.variables.size == size && source.rows.size == size)
        source.rows.forEachIndexed { index, row ->
            val expected = SemanticRational.ofLong(if (edited && index == midpoint) exact - 1 else exact)
            check(row.terms.single().column == index && row.terms.single().coefficient == expected && row.upper == expected)
        }
        fun medianPerCopy(values: LongArray) = values.sorted()[values.size / 2].toDouble() / copies
        val metrics = listOf(
            BenchMetric("copyWallNs", medianPerCopy(wall), "ns/copy", MetricDirection.LOWER),
            BenchMetric("copyCpuNs", medianPerCopy(cpu), "ns/copy", MetricDirection.LOWER),
            BenchMetric("copyBytes", medianPerCopy(bytes), "bytes/copy", MetricDirection.LOWER),
        )
        val details = buildJsonObject {
            put("size", size)
            put("edited", edited)
            put("seed", seed)
            put("replacementIndex", midpoint)
            put("copiesPerSample", copies)
            put("sourceProvenanceVerified", true)
            put("wallNs", JsonArray(wall.map(::JsonPrimitive)))
            put("cpuNs", JsonArray(cpu.map(::JsonPrimitive)))
            put("allocatedBytes", JsonArray(bytes.map(::JsonPrimitive)))
        }
        Files.createDirectories(context.outputDirectory)
        Files.writeString(context.outputDirectory.resolve("copy.json"), BenchProtocol.json.encodeToString(details))
        return BenchResult(case.id, metrics = metrics, artifacts = context.artifacts(), details = details)
    }
}
