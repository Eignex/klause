package com.eignex.klause.bench.lab

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsModel
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchMetric
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResources
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchSuite
import com.eignex.lab.bench.MetricDirection
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.sun.management.ThreadMXBean
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.lang.management.ManagementFactory
import java.security.MessageDigest
import java.util.HexFormat

fun main(args: Array<String>) = BenchCli.execute(MpsSourceAllocationSuite, args)

private enum class Shape { INTEGER, DECIMAL, DUPLICATE, EQUALITY }

private object MpsSourceAllocationSuite : BenchSuite {
    @Volatile
    private var consumed: Any? = null

    private val exactOverrides = SemanticOverrides(feasibilityTolerance = SourceTolerance())
    private val parseWithOverrides = Mps::class.java.methods.singleOrNull { method ->
        method.name == "parse" &&
            method.parameterTypes.contentEquals(arrayOf(String::class.java, SemanticOverrides::class.java))
    }

    private fun exactModel(text: String): MpsModel =
        parseWithOverrides?.invoke(Mps, text, exactOverrides) as? MpsModel ?: Mps.parse(text)

    private fun binaryValue(value: Double): SemanticRational {
        val exact = requireNotNull(BigFraction.ofDouble(value))
        return SemanticRational.of(exact.num, exact.den)
    }

    override fun describe() = BenchDescriptor("mps-source-allocation", "MPS parse and source capture allocation")

    override fun plan(request: BenchRequest): List<BenchCase> = Shape.entries.flatMap { shape ->
        listOf(1024, 8192).flatMap { size ->
            listOf(1, 3, 7).map { seed ->
                val problem = "${shape.name.lowercase()}-$size"
                val id = "$problem/seed-$seed"
                BenchCase(id, parameters = mapOf("size" to "$size", "shape" to shape.name, "seed" to "$seed"),
                    resources = BenchResources(1, 1536, 120), attributes = mapOf(
                        "suite" to "mps-source-allocation", "problem" to problem, "comparisonKey" to id,
                        "pairKey" to id, "recordSchema" to "mps-source-allocation-v1", "seed" to "$seed",
                    ))
            }
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val size = case.parameters.getValue("size").toInt()
        val seed = case.parameters.getValue("seed").toInt()
        val shape = Shape.valueOf(case.parameters.getValue("shape"))
        val text = fixture(size, seed, shape)
        val measurement = ManagementFactory.getThreadMXBean() as ThreadMXBean
        check(measurement.isThreadCpuTimeSupported && measurement.isThreadAllocatedMemorySupported)
        measurement.isThreadCpuTimeEnabled = true
        measurement.isThreadAllocatedMemoryEnabled = true
        val phases = linkedMapOf<String, () -> Any>(
            "parse" to { Mps.parse(text) },
            "default" to { requireNotNull(Mps.parse(text).toLinearSourceProblem()) },
            "exact" to { requireNotNull(exactModel(text).toLinearSourceProblem(exactOverrides)) },
        )
        val metrics = phases.flatMap { (phase, operation) -> measure(phase, size, measurement, operation) }
        val parsed = Mps.parse(text)
        val exact = requireNotNull(exactModel(text).toLinearSourceProblem(exactOverrides))
        val tolerant = requireNotNull(parsed.toLinearSourceProblem())
        val expected = when (shape) {
            Shape.INTEGER -> SemanticRational.ofLong(9007199254740993L)
            Shape.DECIMAL, Shape.EQUALITY -> SemanticRational.of(bigIntOf(123456789L), bigIntOf(100000000L))
            Shape.DUPLICATE -> SemanticRational.of(parseBigInt("100000000000000011"), bigIntOf(100000000000000000L))
        }
        val equality = shape == Shape.EQUALITY
        val rowUpper = if (equality) SemanticRational.of(bigIntOf(201), bigIntOf(2)) else SemanticRational.ofLong(100)
        val fixedValue = SemanticRational.of(bigIntOf(1), bigIntOf(2))
        check(exact.semantics.effective.numericAuthority == NumericAuthority.DECIMAL_LITERALS)
        val binaryDefault = parseWithOverrides != null
        val authority = if (binaryDefault) NumericAuthority.BINARY64_LITERALS else NumericAuthority.DECIMAL_LITERALS
        check(tolerant.semantics.effective.numericAuthority == authority)
        val binaryExpected = if (shape == Shape.DUPLICATE) SemanticRational.ONE else
            binaryValue(BigFraction.of(expected.numerator, expected.denominator).toDouble())
        for ((source, retainingZeros) in listOf(tolerant to false, exact to true)) {
            check(source.variables.size == size && source.rows.size == size)
            val round = binaryDefault && !retainingZeros
            val expectedCoefficient = if (round) binaryExpected else expected
            source.rows.forEachIndexed { index, row ->
                check(row.upper == rowUpper && row.lower == rowUpper.takeIf { equality })
                val expectedCount = if (shape == Shape.INTEGER && !retainingZeros) 7 else 8
                check(row.terms.size == expectedCount && row.terms.single { it.column == index }.coefficient == expectedCoefficient)
            }
            if (equality) check(source.variables.all { it.lower == fixedValue && it.upper == fixedValue })
            check(requireNotNull(source.objective).terms.size == size)
            val expectedConstant = if (round) binaryValue(-0.3) else SemanticRational.of(bigIntOf(-3), bigIntOf(10))
            check(requireNotNull(source.objective).constant == expectedConstant)
        }
        val details = buildJsonObject {
            put("size", size)
            put("shape", shape.name)
            put("seed", seed)
            put("sourceProvenanceVerified", true)
            put("sourceSha256", HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(text.toByteArray())))
        }
        return BenchResult(case.id, metrics = metrics, artifacts = context.artifacts(), details = details)
    }

    private fun measure(
        phase: String,
        size: Int,
        measurement: ThreadMXBean,
        operation: () -> Any,
    ): List<BenchMetric> {
        val thread = Thread.currentThread().threadId()
        val repetitions = (32768 / size).coerceAtLeast(3)
        val warmupEnd = System.nanoTime() + 700_000_000L
        do {
            consumed = operation()
        } while (System.nanoTime() < warmupEnd)
        val wall = LongArray(7)
        val cpu = LongArray(wall.size)
        val bytes = LongArray(wall.size)
        for (sample in wall.indices) {
            val bytesStart = measurement.getThreadAllocatedBytes(thread)
            val cpuStart = measurement.currentThreadCpuTime
            val wallStart = System.nanoTime()
            repeat(repetitions) { consumed = operation() }
            wall[sample] = System.nanoTime() - wallStart
            cpu[sample] = measurement.currentThreadCpuTime - cpuStart
            bytes[sample] = measurement.getThreadAllocatedBytes(thread) - bytesStart
        }
        fun median(values: LongArray) = values.sorted()[values.size / 2].toDouble() / repetitions
        return listOf(
            BenchMetric("${phase}WallNs", median(wall), "ns/model", MetricDirection.LOWER),
            BenchMetric("${phase}CpuNs", median(cpu), "ns/model", MetricDirection.LOWER),
            BenchMetric("${phase}Bytes", median(bytes), "bytes/model", MetricDirection.LOWER),
        )
    }

    private fun fixture(size: Int, seed: Int, shape: Shape): String = buildString {
        val coefficients = when (shape) {
            Shape.INTEGER -> listOf("9007199254740993", "-3", "2", "17", "5", "-9", "0", "12")
            Shape.DECIMAL, Shape.EQUALITY -> listOf("1.23456789", "-3.5e1", "2.25", "17.001", "5.25", "-9.8d-1", "1.213e-7", "12")
            Shape.DUPLICATE -> listOf("1.00000000000000001", "-3.5e1", "2.25", "17.001", "5.25", "-9.8d-1", "1.213e-7", "12")
        }
        append("ROWS\n N OBJ\n")
        val rowType = if (shape == Shape.EQUALITY) 'E' else 'L'
        repeat(size) { append(" $rowType R$it\n") }
        append("COLUMNS\n")
        repeat(size) { column ->
            append(" X$column OBJ 0.125\n")
            coefficients.forEachIndexed { offset, value ->
                val row = (column + seed * offset) and (size - 1)
                append(" X$column R$row $value\n")
                if (shape == Shape.DUPLICATE) {
                    append(" X$column R$row 0.00000000000000010\n")
                }
            }
        }
        append("RHS\n RHS OBJ 0.3\n")
        val side = if (shape == Shape.EQUALITY) "100.500000000000000000000000000000000000" else "100"
        repeat(size) { append(" RHS R$it $side\n") }
        if (shape == Shape.EQUALITY) {
            append("BOUNDS\n")
            repeat(size) { append(" FX BND X$it 0.500000000000000000000000000000000000\n") }
        }
        append("ENDATA\n")
    }
}
